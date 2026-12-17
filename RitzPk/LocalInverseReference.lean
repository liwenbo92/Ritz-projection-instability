import RitzPk.Polynomial.CoefficientUniqueness
import Mathlib.Topology.ContinuousMap.Compact

/-! Point evaluation of total-degree polynomials on one compact set, controlled by
the unweighted integral of their squares on another compact set with interior. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalInverse

open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped RealInnerProductSpace

variable {d k : ℕ}

/-- Restriction to continuous functions on any compact test set. -/
def evaluateOn (k : ℕ) (A : Set (E d)) : Coefficients d k →ₗ[ℝ] C(↥A, ℝ) where
  toFun c := ⟨fun y => evalPolynomial c y.val,
    (evalPolynomial_contDiff c).continuous.comp continuous_subtype_val⟩
  map_add' c b := by
    ext y
    exact congrFun ((polynomialEvalLinear d k).map_add c b) y.val
  map_smul' a c := by
    ext y
    exact congrFun ((polynomialEvalLinear d k).map_smul a c) y.val

theorem cellPolynomialLinear_norm_sq (S : Set (E d)) (hS : IsCompact S)
    (c : Coefficients d k) :
    ‖cellPolynomialLinear k S hS.measurableSet hS.isBounded c‖ ^ 2 =
      ∫ z in S, (evalPolynomial c z) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cellPolynomialLinear_ae k S hS.measurableSet hS.isBounded c] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The constant may depend on both compact sets and on the polynomial degree.
The test set need not lie in the set of integration. -/
theorem compact_estimate (k : ℕ) (A S : Set (E d)) (hA : IsCompact A) (hS : IsCompact S)
    (hne : (interior S).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Coefficients d k) (y : E d), y ∈ A →
      (evalPolynomial c y) ^ 2 ≤ C * ∫ z in S, (evalPolynomial c z) ^ 2 := by
  letI : CompactSpace (↥A) := isCompact_iff_compactSpace.mp hA
  letI := cellPolynomialSpace_finiteDimensional k S hS.measurableSet hS.isBounded
  let e := cellPolynomialEquiv (k := k) S hS.measurableSet hS.isBounded hne
  let D := ((evaluateOn k A).comp e.symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖D‖ ^ 2 + 1, by positivity, ?_⟩
  intro c y hy
  have hb := ((D (e c)).norm_coe_le_norm ⟨y, hy⟩).trans (D.le_opNorm (e c))
  change ‖evalPolynomial (e.symm (e c)) y‖ ≤ _ at hb
  rw [e.symm_apply_apply, Real.norm_eq_abs] at hb
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, mul_pow] at hs
  have he : ‖e c‖ ^ 2 = ∫ z in S, (evalPolynomial c z) ^ 2 :=
    cellPolynomialLinear_norm_sq S hS c
  rw [← he]
  exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

end RitzPk.LocalInverse
