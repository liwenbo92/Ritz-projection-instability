import RitzPk.Analysis.FiniteGradientSolve
import RitzPk.Analysis.PkEssentialSup

/-! Exact-domain Ritz wrapper and its full polynomial specialization. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

section
variable (D : TopologicalSpace.Opens (E d)) (V : Submodule ℝ (H01 D))
  [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))

def finiteTrialRitz : H01 D →L[ℝ] H01 D :=
  (finiteGradientSolveH01 D V hd hD).comp (H01_gradient D)

theorem finiteTrialRitz_mem (w : H01 D) : finiteTrialRitz D V hd hD w ∈ V :=
  finiteGradientSolveH01_mem D V hd hD _

theorem finiteTrialRitz_variational (w : H01 D) (v : V) :
    H01_dirichlet D (finiteTrialRitz D V hd hD w) (v : H01 D) = H01_dirichlet D w (v : H01 D) :=
  finiteGradientSolve_variational D V hd hD _ v

theorem finiteTrialRitz_eq_self (w : H01 D) (hw : w ∈ V) : finiteTrialRitz D V hd hD w = w :=
  (finiteGradientSolve_unique D V hd hD (H01_gradient D w) w hw (fun _ => rfl)).symm

theorem finiteTrialRitz_idempotent (w : H01 D) :
    finiteTrialRitz D V hd hD (finiteTrialRitz D V hd hD w) = finiteTrialRitz D V hd hD w :=
  finiteTrialRitz_eq_self D V hd hD _ (finiteTrialRitz_mem D V hd hD w)

theorem finiteTrialRitz_gradient_norm_le (w : H01 D) :
    ‖H01_gradient D (finiteTrialRitz D V hd hD w)‖ ≤ ‖H01_gradient D w‖ :=
  finiteGradientSolve_gradient_norm_le D V hd hD _

theorem finiteTrialRitz_best_approximation (w : H01 D) (v : V) :
    ‖H01_gradient D (w - finiteTrialRitz D V hd hD w)‖ ≤ ‖H01_gradient D (w - (v : H01 D))‖ := by
  simpa only [map_sub, finiteTrialRitz, ContinuousLinearMap.comp_apply] using finiteGradientSolve_best_approximation D V hd hD (H01_gradient D w) v

end

section
variable {ι : Type*} [Fintype ι]
variable (hd : 2 ≤ d) (D : TopologicalSpace.Opens (E d))
  (hD : Bornology.IsBounded (D : Set (E d))) (degree : ι → ℕ) (cells : ι → Set (E d))
  (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
  (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)

def fullAffinePRitz : H01 D →L[ℝ] H01 D := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  exact finiteTrialRitz D (fullAffineP D degree cells hcell hbounded) hd hD

theorem fullAffinePRitz_mem (w : H01 D) :
    fullAffinePRitz hd D hD degree cells hcell hbounded hcover w ∈ fullAffineP D degree cells hcell hbounded := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  exact finiteTrialRitz_mem D _ hd hD w

theorem fullAffinePRitz_variational (w : H01 D) (v : fullAffineP D degree cells hcell hbounded) :
    H01_dirichlet D (fullAffinePRitz hd D hD degree cells hcell hbounded hcover w) (v : H01 D) =
      H01_dirichlet D w (v : H01 D) := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  exact finiteTrialRitz_variational D _ hd hD w v

theorem fullAffinePRitz_integral_variational (w : H01 D) (v : fullAffineP D degree cells hcell hbounded) :
    (∫ x in (D : Set (E d)), inner ℝ
        (H01_gradient D (fullAffinePRitz hd D hD degree cells hcell hbounded hcover w) x)
        (H01_gradient D (v : H01 D) x)) =
      ∫ x in (D : Set (E d)), inner ℝ (H01_gradient D w x) (H01_gradient D (v : H01 D) x) := by
  simpa only [← H01_dirichlet_eq_setIntegral] using
    fullAffinePRitz_variational hd D hD degree cells hcell hbounded hcover w v

theorem fullAffinePRitz_unique (w u : H01 D) (hu : u ∈ fullAffineP D degree cells hcell hbounded)
    (hv : ∀ v : fullAffineP D degree cells hcell hbounded,
      H01_dirichlet D u (v : H01 D) = H01_dirichlet D w (v : H01 D)) :
    u = fullAffinePRitz hd D hD degree cells hcell hbounded hcover w := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  exact finiteGradientSolve_unique D _ hd hD (H01_gradient D w) u hu hv

theorem fullAffinePRitz_gradient_norm_le (w : H01 D) :
    ‖H01_gradient D (fullAffinePRitz hd D hD degree cells hcell hbounded hcover w)‖ ≤ ‖H01_gradient D w‖ := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  exact finiteTrialRitz_gradient_norm_le D _ hd hD w

theorem fullAffinePRitz_best_approximation (w : H01 D) (v : fullAffineP D degree cells hcell hbounded) :
    ‖H01_gradient D (w - fullAffinePRitz hd D hD degree cells hcell hbounded hcover w)‖ ≤
      ‖H01_gradient D (w - (v : H01 D))‖ := by
  letI := fullAffineP_finiteDimensional D degree cells hcell hbounded hcover
  exact finiteTrialRitz_best_approximation D _ hd hD w v

def fullAffinePRitzLpTop : H01 D →L[ℝ] Lp ℝ ∞ (volume.restrict (D : Set (E d))) :=
  (fullAffinePLpTop D degree cells hcell hbounded hcover).comp
    ((fullAffinePRitz hd D hD degree cells hcell hbounded hcover).codRestrict _
      (fullAffinePRitz_mem hd D hD degree cells hcell hbounded hcover))

theorem fullAffinePRitz_essentialSup_ne_top (w : H01 D) :
    eLpNorm (H01_value D (fullAffinePRitz hd D hD degree cells hcell hbounded hcover w)) ∞
      (volume.restrict (D : Set (E d))) ≠ ⊤ :=
  fullAffineP_essentialSup_ne_top D degree cells hcell hbounded hcover
    ⟨_,fullAffinePRitz_mem hd D hD degree cells hcell hbounded hcover w⟩

theorem fullAffinePRitzLpTop_norm (w : H01 D) :
    ‖fullAffinePRitzLpTop hd D hD degree cells hcell hbounded hcover w‖ =
      (eLpNorm (H01_value D (fullAffinePRitz hd D hD degree cells hcell hbounded hcover w)) ∞
        (volume.restrict (D : Set (E d)))).toReal :=
  fullAffinePLpTop_norm D degree cells hcell hbounded hcover
    ⟨_,fullAffinePRitz_mem hd D hD degree cells hcell hbounded hcover w⟩

end

abbrev fullAffinePkRitz {ι : Type*} [Fintype ι] (hd : 2 ≤ d)
    (D : TopologicalSpace.Opens (E d)) (hD : Bornology.IsBounded (D : Set (E d))) (k : ℕ)
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i) : H01 D →L[ℝ] H01 D :=
  fullAffinePRitz hd D hD (fun _ => k) cells hcell hbounded hcover

end RitzPk
