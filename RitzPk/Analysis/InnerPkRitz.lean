import RitzPk.Analysis.PkRitz
import RitzMain.Analysis.InnerAffineRitz

/-! The bounded computational-domain solver accepts the gradient of an
arbitrary ambient H01 input; no outer boundedness or illegal Dirichlet
restriction is assumed. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}
section
variable (D Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω) (V : Submodule ℝ (H01 D))

def extendedTrial : Submodule ℝ (H01 Ω) := V.map (H01_inclusion h).toLinearMap

theorem mem_extendedTrial_iff (w : H01 Ω) : w ∈ extendedTrial D Ω h V ↔
    ∃ v : H01 D, v ∈ V ∧ H01_inclusion h v = w := Iff.rfl

theorem extendedTrial_finiteDimensional [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (extendedTrial D Ω h V) := by
  unfold extendedTrial
  infer_instance

variable [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))

def innerFiniteTrialRitz : H01 Ω →L[ℝ] H01 Ω :=
  (H01_inclusion h).toContinuousLinearMap.comp
    ((finiteGradientSolveH01 D V hd hD).comp (H01_gradient Ω))

theorem innerFiniteTrialRitz_apply (w : H01 Ω) : innerFiniteTrialRitz D Ω h V hd hD w =
    H01_inclusion h (finiteGradientSolveH01 D V hd hD (H01_gradient Ω w)) := rfl

theorem innerFiniteTrialRitz_mem (w : H01 Ω) : innerFiniteTrialRitz D Ω h V hd hD w ∈ extendedTrial D Ω h V :=
  ⟨_,finiteGradientSolveH01_mem D V hd hD _,rfl⟩

theorem innerFiniteTrialRitz_gradient (w : H01 Ω) :
    H01_gradient Ω (innerFiniteTrialRitz D Ω h V hd hD w) =
      H01_gradient D (finiteGradientSolveH01 D V hd hD (H01_gradient Ω w)) := by
  rw [innerFiniteTrialRitz_apply, H01_inclusion_gradient]

theorem innerFiniteTrialRitz_variational (w : H01 Ω) (v : extendedTrial D Ω h V) :
    H01_dirichlet Ω (innerFiniteTrialRitz D Ω h V hd hD w) (v : H01 Ω) = H01_dirichlet Ω w (v : H01 Ω) := by
  obtain ⟨z,hz,he⟩ := v.property
  change H01_inclusion h z = (v : H01 Ω) at he
  rw [← he]
  simp only [H01_dirichlet, innerFiniteTrialRitz_gradient, H01_inclusion_gradient]
  exact finiteGradientSolve_variational D V hd hD (H01_gradient Ω w) ⟨z,hz⟩

/-- Literal equation on the actual computational domain, even for ambient
inputs with nonzero trace on its boundary. -/
theorem innerFiniteTrialRitz_integral_variational (w : H01 Ω) (v : V) :
    (∫ x in (D : Set (E d)), inner ℝ
      (H01_gradient Ω (innerFiniteTrialRitz D Ω h V hd hD w) x)
      (H01_gradient D (v : H01 D) x)) =
      ∫ x in (D : Set (E d)), inner ℝ (H01_gradient Ω w x) (H01_gradient D (v : H01 D) x) := by
  rw [innerFiniteTrialRitz_gradient]
  exact finiteGradientSolve_integral_variational D V hd hD (H01_gradient Ω w) v

theorem innerFiniteTrialRitz_gradient_norm_le (w : H01 Ω) :
    ‖H01_gradient Ω (innerFiniteTrialRitz D Ω h V hd hD w)‖ ≤ ‖H01_gradient Ω w‖ := by
  rw [innerFiniteTrialRitz_gradient]
  exact finiteGradientSolve_gradient_norm_le D V hd hD _

theorem innerFiniteTrialRitz_best_approximation (w : H01 Ω) (v : extendedTrial D Ω h V) :
    ‖H01_gradient Ω (w - innerFiniteTrialRitz D Ω h V hd hD w)‖ ≤
      ‖H01_gradient Ω (w - (v : H01 Ω))‖ := by
  obtain ⟨z,hz,he⟩ := v.property
  change H01_inclusion h z = (v : H01 Ω) at he
  rw [← he, map_sub, map_sub, innerFiniteTrialRitz_gradient, H01_inclusion_gradient]
  exact finiteGradientSolve_best_approximation D V hd hD (H01_gradient Ω w) ⟨z,hz⟩

/-- Identity on the entire extended trial space, without ambient Poincare. -/
theorem innerFiniteTrialRitz_eq_self (w : H01 Ω) (hw : w ∈ extendedTrial D Ω h V) :
    innerFiniteTrialRitz D Ω h V hd hD w = w := by
  obtain ⟨z,hz,he⟩ := hw
  change H01_inclusion h z = w at he
  rw [← he, innerFiniteTrialRitz_apply, H01_inclusion_gradient]
  exact congrArg (H01_inclusion h)
    (finiteGradientSolve_unique D V hd hD (H01_gradient D z) z hz (fun _ => rfl)).symm

theorem innerFiniteTrialRitz_idempotent (w : H01 Ω) :
    innerFiniteTrialRitz D Ω h V hd hD (innerFiniteTrialRitz D Ω h V hd hD w) =
      innerFiniteTrialRitz D Ω h V hd hD w :=
  innerFiniteTrialRitz_eq_self D Ω h V hd hD _ (innerFiniteTrialRitz_mem D Ω h V hd hD w)

/-- Moving-domain comparison against any legal extended trial function.
The plus sign between transport and approximation errors is essential. -/
theorem innerFiniteTrialRitz_comparison (f fJ : H01 Ω) (v : extendedTrial D Ω h V) :
    ‖H01_gradient Ω (innerFiniteTrialRitz D Ω h V hd hD fJ - f)‖ ≤
      ‖H01_gradient Ω (fJ-f)‖ + ‖H01_gradient Ω (f-(v : H01 Ω))‖ := by
  let P := innerFiniteTrialRitz D Ω h V hd hD
  have he : P fJ - f = (P fJ-P f) + (P f-f) := by abel
  change ‖H01_gradient Ω (P fJ-f)‖ ≤ _
  rw [he, map_add]
  calc
    _ ≤ ‖H01_gradient Ω (P fJ-P f)‖ + ‖H01_gradient Ω (P f-f)‖ := norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · rw [← P.map_sub]
        exact innerFiniteTrialRitz_gradient_norm_le D Ω h V hd hD (fJ-f)
      · calc
          ‖H01_gradient Ω (P f-f)‖ = ‖H01_gradient Ω (f-P f)‖ := by
            simp only [map_sub]
            exact norm_sub_rev _ _
          _ ≤ _ := innerFiniteTrialRitz_best_approximation D Ω h V hd hD f v

end

section
variable {ι : Type*} [Fintype ι]
variable (hd : 2 ≤ d) (D Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
  (hD : Bornology.IsBounded (D : Set (E d))) (degree : ι → ℕ) (cells : ι → Set (E d))
  (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
  (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)

def innerAffinePRitz : H01 Ω →L[ℝ] H01 Ω := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  exact innerFiniteTrialRitz D Ω h (fullAffineP D degree cells hcell hbounded) hd hD

theorem innerAffinePRitz_mem (w : H01 Ω) :
    innerAffinePRitz hd D Ω h hD degree cells hcell hbounded hcover w ∈
      extendedTrial D Ω h (fullAffineP D degree cells hcell hbounded) := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  exact innerFiniteTrialRitz_mem D Ω h _ hd hD w

theorem innerAffinePRitz_variational (w : H01 Ω)
    (v : extendedTrial D Ω h (fullAffineP D degree cells hcell hbounded)) :
    H01_dirichlet Ω (innerAffinePRitz hd D Ω h hD degree cells hcell hbounded hcover w) (v : H01 Ω) =
      H01_dirichlet Ω w (v : H01 Ω) := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  exact innerFiniteTrialRitz_variational D Ω h _ hd hD w v

theorem innerAffinePRitz_integral_variational (w : H01 Ω) (v : fullAffineP D degree cells hcell hbounded) :
    (∫ x in (D : Set (E d)), inner ℝ
        (H01_gradient Ω (innerAffinePRitz hd D Ω h hD degree cells hcell hbounded hcover w) x)
        (H01_gradient D (v : H01 D) x)) =
      ∫ x in (D : Set (E d)), inner ℝ (H01_gradient Ω w x) (H01_gradient D (v : H01 D) x) := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  exact innerFiniteTrialRitz_integral_variational D Ω h _ hd hD w v

include hcover in
theorem extendedAffineP_essentialSup_ne_top
    (w : extendedTrial D Ω h (fullAffineP D degree cells hcell hbounded)) :
    eLpNorm (H01_value Ω (w : H01 Ω)) ∞ (volume.restrict (Ω : Set (E d))) ≠ ⊤ := by
  obtain ⟨v,hv,he⟩ := w.property
  change H01_inclusion h v = (w : H01 Ω) at he
  rw [← he, inclusion_eLpNorm]
  exact fullAffineP_essentialSup_ne_top D degree cells hcell hbounded hcover ⟨v,hv⟩

def innerAffinePRitzLpTop : H01 Ω →L[ℝ] Lp ℝ ∞ (volume.restrict (Ω : Set (E d))) := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  letI := extendedTrial_finiteDimensional D Ω h (fullAffineP D degree cells hcell hbounded)
  exact (H01_finiteDimensionalLpTop Ω _ (extendedAffineP_essentialSup_ne_top D Ω h degree cells hcell hbounded hcover)).comp
    ((innerAffinePRitz hd D Ω h hD degree cells hcell hbounded hcover).codRestrict _
      (innerAffinePRitz_mem hd D Ω h hD degree cells hcell hbounded hcover))

end
end RitzPk
