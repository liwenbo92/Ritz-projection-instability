import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.WeakGradient
open MeasureTheory
open scoped Distributions NNReal ENNReal

variable {d : ℕ}

/-- Integration by parts against an actual smooth compactly supported
test. The Lipschitz function itself need not have compact support. -/
theorem integral_fderiv_test {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (φ : TestFunction Ω ℝ ⊤) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ x : EuclideanSpace ℝ (Fin d), f x * fderiv ℝ φ x v) =
      -(∫ x : EuclideanSpace ℝ (Fin d), fderiv ℝ f x v * φ x) := by
  obtain ⟨D, hφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have h := hf.integral_lineDeriv_mul_eq (μ := volume) hφ φ.hasCompactSupport v
  have hleft : (∫ x : EuclideanSpace ℝ (Fin d), lineDeriv ℝ f x v * φ x) =
      ∫ x : EuclideanSpace ℝ (Fin d), fderiv ℝ f x v * φ x := by
    apply integral_congr_ae
    filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  have hright : (∫ x : EuclideanSpace ℝ (Fin d), lineDeriv ℝ φ x (-v) * f x) =
      -(∫ x : EuclideanSpace ℝ (Fin d), f x * fderiv ℝ φ x v) := by
    simp_rw [lineDeriv_neg, (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
      neg_mul, mul_comm (fderiv ℝ φ _ v), integral_neg]
  rw [hleft, hright] at h
  linarith

/-- The same weak identity uses the actual Euclidean Fréchet gradient. -/
theorem integral_gradient_test {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (φ : TestFunction Ω ℝ ⊤) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ x : EuclideanSpace ℝ (Fin d), f x * fderiv ℝ φ x v) =
      -(∫ x : EuclideanSpace ℝ (Fin d), inner ℝ (gradient f x) v * φ x) := by
  simpa only [inner_gradient_left] using integral_fderiv_test hf Ω φ v

/-- Compact support and global Lipschitz continuity imply actual Lp
membership of the function and its Fréchet derivative, for every p. -/
theorem compact_lipschitz_memLp_fderiv {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f) (p : ℝ≥0∞) :
    MemLp f p volume ∧ MemLp (fderiv ℝ f) p volume := by
  refine ⟨hf.continuous.memLp_of_hasCompactSupport hs, ?_⟩
  apply (hs.fderiv ℝ).memLp_of_bound (measurable_fderiv ℝ f).aestronglyMeasurable (C : ℝ)
  exact Filter.Eventually.of_forall (fun x => norm_fderiv_le_of_lipschitz ℝ hf)

/-- The actual gradient retains compact topological support. -/
theorem hasCompactSupport_gradient {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : HasCompactSupport f) : HasCompactSupport (gradient f) := by
  exact (hs.fderiv ℝ).comp_left
    (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)

/-- Compactly supported Lipschitz functions have an actual Lp Euclidean
gradient, including the p=2 integrability needed for later analysis. -/
theorem compact_lipschitz_memLp_gradient {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f) (p : ℝ≥0∞) :
    MemLp (gradient f) p volume := by
  have hm : Measurable (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ f)
  apply (hasCompactSupport_gradient hs).memLp_of_bound hm.aestronglyMeasurable (C : ℝ)
  exact Filter.Eventually.of_forall (fun x => by
    simpa only [gradient, LinearIsometryEquiv.norm_map] using
      norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x))

/-- The actual Lebesgue-restricted weak identity. The test and its derivative
vanish outside Ω, as their topological supports are contained in Ω. -/
theorem setIntegral_gradient_test {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (φ : TestFunction Ω ℝ ⊤) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * fderiv ℝ φ x v) =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), inner ℝ (gradient f x) v * φ x) := by
  have htest : ∀ x : EuclideanSpace ℝ (Fin d),
      x ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))) → x ∉ tsupport φ := by
    intro x hx hs
    exact hx (φ.tsupport_subset hs)
  have hleft : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * fderiv ℝ φ x v) =
      ∫ x : EuclideanSpace ℝ (Fin d), f x * fderiv ℝ φ x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (htest x hx)]
    simp
  have hright :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), inner ℝ (gradient f x) v * φ x) =
      ∫ x : EuclideanSpace ℝ (Fin d), inner ℝ (gradient f x) v * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (htest x hx), mul_zero]
  rw [hleft, hright]
  exact integral_gradient_test hf Ω φ v

end RitzMain.Analysis.WeakGradient
