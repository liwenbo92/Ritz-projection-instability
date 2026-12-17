import RitzMain.Analysis.H01Energy
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A single actual finite trial solver with ambient L² gradient load.
Boundedness is required only on the computational domain, not on the domain
from which the gradient load originates. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set

variable {d : ℕ}

section
variable (D : TopologicalSpace.Opens (E d)) (V : Submodule ℝ (H01 D))

/-- The actual Euclidean weak-gradient map of the finite trial subspace. -/
def trialGradient : V →L[ℝ] GradientL2 d := (H01_gradient D).comp V.subtypeL

def trialGradientRange : Submodule ℝ (GradientL2 d) := (trialGradient D V).range

theorem trialGradient_apply (v : V) : trialGradient D V v = H01_gradient D (v : H01 D) := rfl

theorem trialGradient_injective (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d))) :
    Function.Injective (trialGradient D V) := by
  intro u v huv
  apply Subtype.ext
  exact H01_gradient_injective hd D hD huv

theorem trialGradientRange_finiteDimensional [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (trialGradientRange D V) := by
  unfold trialGradientRange
  infer_instance

/-- The inverse exists because of Poincare on D and finite-dimensional
closedness, not a supplied discrete solution oracle. -/
def trialGradientEquiv [FiniteDimensional ℝ V] (hd : 2 ≤ d)
    (hD : Bornology.IsBounded (D : Set (E d))) : V ≃L[ℝ] trialGradientRange D V := by
  let e : V ≃ₗ[ℝ] trialGradientRange D V := LinearEquiv.ofInjective
    (trialGradient D V).toLinearMap (trialGradient_injective D V hd hD)
  exact LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := V) (F := trialGradientRange D V) e

theorem trialGradientEquiv_coe [FiniteDimensional ℝ V] (hd : 2 ≤ d)
    (hD : Bornology.IsBounded (D : Set (E d))) (v : V) :
    (trialGradientEquiv D V hd hD v : GradientL2 d) = trialGradient D V v := rfl

variable [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))

/-- Codomain-restricted orthogonal projection into the actual gradient image. -/
def projectTrialGradient : GradientL2 d →L[ℝ] trialGradientRange D V := by
  letI := trialGradientRange_finiteDimensional D V
  exact (trialGradientRange D V).starProjection.codRestrict _
    (Submodule.starProjection_apply_mem _)

/-- The solution has codomain V, not an arbitrary chosen coefficient span. -/
def finiteGradientSolve : GradientL2 d →L[ℝ] V :=
  (trialGradientEquiv D V hd hD).symm.toContinuousLinearMap.comp (projectTrialGradient D V)

def finiteGradientSolveH01 : GradientL2 d →L[ℝ] H01 D :=
  V.subtypeL.comp (finiteGradientSolve D V hd hD)

theorem finiteGradientSolveH01_mem (g : GradientL2 d) :
    finiteGradientSolveH01 D V hd hD g ∈ V :=
  (finiteGradientSolve D V hd hD g).property

theorem finiteGradientSolve_gradient (g : GradientL2 d) :
    letI := trialGradientRange_finiteDimensional D V
    H01_gradient D (finiteGradientSolveH01 D V hd hD g) =
      (trialGradientRange D V).starProjection g := by
  letI := trialGradientRange_finiteDimensional D V
  exact congrArg (fun z : trialGradientRange D V => (z : GradientL2 d))
    ((trialGradientEquiv D V hd hD).apply_symm_apply (projectTrialGradient D V g))

theorem finiteGradientSolve_variational (g : GradientL2 d) (v : V) :
    H01_dirichlet D (finiteGradientSolveH01 D V hd hD g) (v : H01 D) =
      inner ℝ g (H01_gradient D (v : H01 D)) := by
  letI := trialGradientRange_finiteDimensional D V
  have hv : H01_gradient D (v : H01 D) ∈ trialGradientRange D V := ⟨v, rfl⟩
  unfold H01_dirichlet
  rw [finiteGradientSolve_gradient]
  have hz := Submodule.starProjection_inner_eq_zero (K := trialGradientRange D V)
    g (H01_gradient D (v : H01 D)) hv
  rw [inner_sub_left] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The load functional really integrates on D, even if g is nonzero outside D. -/
theorem gradientLoad_eq_setIntegral (g : GradientL2 d) (v : H01 D) :
    inner ℝ g (H01_gradient D v) =
      ∫ x in (D : Set (E d)), inner ℝ (g x) (H01_gradient D v x) := by
  change (∫ x : E d, inner ℝ (g x) (H01_gradient D v x)) = _
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(H01_zero_outside D v.property).2] with x hx hxD
  change inner ℝ (g x) ((v : GraphL2 d).2 x) = 0
  rw [hx hxD, inner_zero_right]

theorem finiteGradientSolve_integral_variational (g : GradientL2 d) (v : V) :
    (∫ x in (D : Set (E d)), inner ℝ
        (H01_gradient D (finiteGradientSolveH01 D V hd hD g) x)
        (H01_gradient D (v : H01 D) x)) =
      ∫ x in (D : Set (E d)), inner ℝ (g x) (H01_gradient D (v : H01 D) x) := by
  rw [← H01_dirichlet_eq_setIntegral, finiteGradientSolve_variational,
    gradientLoad_eq_setIntegral]

theorem finiteGradientSolve_unique (g : GradientL2 d) (u : H01 D) (hu : u ∈ V)
    (hvar : ∀ v : V, H01_dirichlet D u (v : H01 D) =
      inner ℝ g (H01_gradient D (v : H01 D))) :
    u = finiteGradientSolveH01 D V hd hD g := by
  let r := finiteGradientSolveH01 D V hd hD g
  have hdiff : u - r ∈ V := V.sub_mem hu (finiteGradientSolveH01_mem D V hd hD g)
  have ha := hvar ⟨u-r, hdiff⟩
  have hb := finiteGradientSolve_variational D V hd hD g ⟨u-r, hdiff⟩
  have hz : H01_dirichlet D (u-r) (u-r) = 0 := by
    have he : H01_dirichlet D (u-r) (u-r) =
        H01_dirichlet D u (u-r) - H01_dirichlet D r (u-r) := by
      simp only [H01_dirichlet, map_sub, inner_sub_left]
    rw [he]
    exact sub_eq_zero.mpr (ha.trans hb.symm)
  exact sub_eq_zero.mp ((H01_dirichlet_self_eq_zero_iff hd D hD (u-r)).mp hz)

include hd hD in
theorem existsUnique_finiteGradientSolve (g : GradientL2 d) :
    ∃! u : H01 D, u ∈ V ∧ ∀ v : V,
      H01_dirichlet D u (v : H01 D) = inner ℝ g (H01_gradient D (v : H01 D)) := by
  refine ⟨finiteGradientSolveH01 D V hd hD g,
    ⟨finiteGradientSolveH01_mem D V hd hD g, finiteGradientSolve_variational D V hd hD g⟩, ?_⟩
  rintro u ⟨hu, hv⟩
  exact finiteGradientSolve_unique D V hd hD g u hu hv

theorem finiteGradientSolve_gradient_norm_le (g : GradientL2 d) :
    ‖H01_gradient D (finiteGradientSolveH01 D V hd hD g)‖ ≤ ‖g‖ := by
  letI := trialGradientRange_finiteDimensional D V
  rw [finiteGradientSolve_gradient]
  exact Submodule.norm_starProjection_apply_le _ _

theorem finiteGradientSolve_best_approximation (g : GradientL2 d) (v : V) :
    ‖g - H01_gradient D (finiteGradientSolveH01 D V hd hD g)‖ ≤
      ‖g - H01_gradient D (v : H01 D)‖ := by
  letI := trialGradientRange_finiteDimensional D V
  have hv : H01_gradient D (v : H01 D) ∈ trialGradientRange D V := ⟨v, rfl⟩
  rw [finiteGradientSolve_gradient, Submodule.starProjection_minimal]
  apply ciInf_le _ (⟨_, hv⟩ : trialGradientRange D V)
  exact ⟨0, by rintro x ⟨z, rfl⟩; exact norm_nonneg _⟩

/-- The load solver is Lipschitz in the physical gradient norm. -/
theorem finiteGradientSolve_gradient_sub_le (g g' : GradientL2 d) :
    ‖H01_gradient D (finiteGradientSolveH01 D V hd hD g -
      finiteGradientSolveH01 D V hd hD g')‖ ≤ ‖g - g'‖ := by
  rw [← map_sub (finiteGradientSolveH01 D V hd hD)]
  exact finiteGradientSolve_gradient_norm_le D V hd hD (g-g')

end
end RitzPk
