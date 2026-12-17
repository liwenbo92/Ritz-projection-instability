import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
Actual physical continuous-linear perturbations and inverse bounds.
The margin is constructed from the norm of a genuine inverse. Finite-dimensional
surjectivity is proved after injectivity, giving an actual linear equivalence.
No perturbed invertibility or simplex shape conclusion is a premise.
-/

set_option autoImplicit false
open Set
open scoped NNReal

namespace RitzMain.Geometry
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def inverseMargin (A : E ≃L[ℝ] F) : ℝ := 1 / (‖A.symm.toContinuousLinearMap‖ + 1)

theorem inverseMargin_pos (A : E ≃L[ℝ] F) : 0 < inverseMargin A := by
  unfold inverseMargin
  positivity

theorem inverseMargin_bound (A : E ≃L[ℝ] F) (v : E) :
    inverseMargin A * ‖v‖ ≤ ‖A v‖ := by
  have hden : 0 < ‖A.symm.toContinuousLinearMap‖ + 1 := by positivity
  have hi : ‖v‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A v‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] using
      A.symm.toContinuousLinearMap.le_opNorm (A v)
  change (1 / (‖A.symm.toContinuousLinearMap‖ + 1)) * ‖v‖ ≤ ‖A v‖
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith [norm_nonneg (A v)]

theorem lower_bound_under_operator_perturbation {A B : E →L[ℝ] F} {μ ε : ℝ}
    (hA : ∀ v, μ * ‖v‖ ≤ ‖A v‖) (hAB : ‖B - A‖ ≤ ε) (v : E) :
    (μ - ε) * ‖v‖ ≤ ‖B v‖ := by
  have hdiff : ‖A v - B v‖ ≤ ε * ‖v‖ := by
    rw [norm_sub_rev]
    exact ((B - A).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hAB (norm_nonneg v))
  have ht : ‖A v‖ ≤ ‖A v - B v‖ + ‖B v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (A v - B v) (B v)
  have ha := hA v
  nlinarith

theorem upper_bound_under_operator_perturbation {A B : E →L[ℝ] F} {M ε : ℝ}
    (hA : ∀ v, ‖A v‖ ≤ M * ‖v‖) (hAB : ‖B - A‖ ≤ ε) (v : E) :
    ‖B v‖ ≤ (M + ε) * ‖v‖ := by
  have hdiff : ‖B v - A v‖ ≤ ε * ‖v‖ :=
    ((B - A).le_opNorm v).trans (mul_le_mul_of_nonneg_right hAB (norm_nonneg v))
  have ht : ‖B v‖ ≤ ‖B v - A v‖ + ‖A v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (B v - A v) (A v)
  have ha := hA v
  nlinarith

variable [FiniteDimensional ℝ E]

/-- A positive norm lower bound and one genuine equivalence of the model spaces
give an actual inverse for the new linear map. The lower bound is quantitative;
surjectivity is derived rather than assumed. -/
theorem exists_linearEquiv_of_lower_bound (A : E ≃L[ℝ] F) (B : E →L[ℝ] F)
    {μ : ℝ} (hμ : 0 < μ) (hlower : ∀ v, μ * ‖v‖ ≤ ‖B v‖) :
    ∃ T : E ≃L[ℝ] F, T.toContinuousLinearMap = B ∧
      (∀ y, ‖T.symm y‖ ≤ μ⁻¹ * ‖y‖) := by
  have hinj : Function.Injective B := by
    intro x y hxy
    have hzero : B (x - y) = 0 := by simp only [map_sub, hxy, sub_self]
    have h := hlower (x - y)
    rw [hzero, norm_zero] at h
    have hnorm : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  let C : E →ₗ[ℝ] E := A.symm.toLinearMap.comp B.toLinearMap
  have hCinj : Function.Injective C := A.symm.injective.comp hinj
  have hCsurj : Function.Surjective C := LinearMap.surjective_of_injective hCinj
  have hsurj : Function.Surjective B := by
    intro y
    obtain ⟨x, hx⟩ := hCsurj (A.symm y)
    exact ⟨x, A.symm.injective hx⟩
  let e : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective B.toLinearMap ⟨hinj, hsurj⟩
  have h_inv (y : F) : ‖e.symm y‖ ≤ μ⁻¹ * ‖y‖ := by
    have h := hlower (e.symm y)
    have heq : B (e.symm y) = y := e.apply_symm_apply y
    rw [heq] at h
    rw [mul_comm μ⁻¹, ← div_eq_mul_inv]
    apply (le_div_iff₀ hμ).mpr
    simpa only [mul_comm] using h
  let T : E ≃L[ℝ] F := e.toContinuousLinearEquivOfBounds ‖B‖ μ⁻¹
    B.le_opNorm h_inv
  refine ⟨T, ?_, h_inv⟩
  ext v
  rfl

/-- Uniform half-margin control produces a genuine perturbed equivalence and
norm bounds in both directions. Constants depend on A before the new map. -/
theorem exists_small_linear_perturbation_bounds (A : E ≃L[ℝ] F) :
    ∃ μ M : ℝ, 0 < μ ∧ 0 < M ∧ ∀ B : E →L[ℝ] F,
      ‖B - A.toContinuousLinearMap‖ ≤ μ / 2 →
      ∃ T : E ≃L[ℝ] F, T.toContinuousLinearMap = B ∧
        (∀ v, (μ / 2) * ‖v‖ ≤ ‖B v‖) ∧
        (∀ v, ‖B v‖ ≤ M * ‖v‖) ∧
        (∀ y, ‖T.symm y‖ ≤ (2 / μ) * ‖y‖) := by
  let μ := inverseMargin A
  let M := ‖A.toContinuousLinearMap‖ + μ / 2 + 1
  have hμ : 0 < μ := inverseMargin_pos A
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨μ, M, hμ, hM, ?_⟩
  intro B hB
  have hlower (v : E) : (μ / 2) * ‖v‖ ≤ ‖B v‖ := by
    have h := lower_bound_under_operator_perturbation (inverseMargin_bound A) hB v
    convert h using 1 <;> ring
  obtain ⟨T, hT, hi⟩ := exists_linearEquiv_of_lower_bound A B (half_pos hμ) hlower
  refine ⟨T, hT, hlower, ?_, ?_⟩
  · intro v
    have h := upper_bound_under_operator_perturbation A.toContinuousLinearMap.le_opNorm hB v
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
    dsimp only [M]
    linarith
  · intro y
    simpa only [inv_div, inv_inv, one_div] using hi y

end
end RitzMain.Geometry
