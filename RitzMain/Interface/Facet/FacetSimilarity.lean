import RitzMain.Analysis.UpperConeEnergy
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
Exact positive similarity scaling of actual whole-space Dirichlet energy.
All measures are Euclidean volume and the coordinate change is a linear
isometry followed by dilation and translation.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Module

variable {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
variable [InnerProductSpace ℝ A] [InnerProductSpace ℝ B]

theorem contDiff_facetSimilarity (e : A ≃ₗᵢ[ℝ] B) (c : B) (H : ℝ)
    {f : B → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun p : A => f (c + e (H • p))) := by
  let L : A →L[ℝ] B := H • (e : A →L[ℝ] B)
  have hL : ContDiff ℝ 1 (fun p : A => c + L p) :=
    contDiff_const.add L.contDiff
  have hfun : (fun x : A => c + e (H • x)) = fun x => c + L x := by
    funext x
    rw [map_smul]
    rfl
  change ContDiff ℝ 1 (f ∘ fun x : A => c + e (H • x))
  rw [hfun]
  exact hf.comp hL

theorem hasCompactSupport_facetSimilarity (e : A ≃ₗᵢ[ℝ] B) (c : B) {H : ℝ}
    (hH : H ≠ 0) {f : B → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun p : A => f (c + e (H • p))) :=
  hf.comp_homeomorph ((Homeomorph.smulOfNeZero H hH).trans
    (e.toHomeomorph.trans (Homeomorph.addLeft c)))

theorem norm_fderiv_facetSimilarity (e : A ≃ₗᵢ[ℝ] B) (c : B) {H : ℝ} (hH : 0 ≤ H)
    {f : B → ℝ} (hf : ContDiff ℝ 1 f) (p : A) :
    ‖fderiv ℝ (fun x : A => f (c + e (H • x))) p‖ =
      H * ‖fderiv ℝ f (c + e (H • p))‖ := by
  let L : A →L[ℝ] B := H • (e : A →L[ℝ] B)
  have hfun : (fun x : A => c + e (H • x)) = fun x => c + L x := by
    funext x
    rw [map_smul]
    rfl
  have hL : HasFDerivAt (fun x : A => c + e (H • x)) L p := by
    rw [hfun]
    exact L.hasFDerivAt.const_add c
  have h : fderiv ℝ (fun x : A => f (c + e (H • x))) p =
      (fderiv ℝ f (c + e (H • p))).comp L :=
    ((hf.differentiable (by norm_num) _).hasFDerivAt.comp p hL).fderiv
  rw [h]
  dsimp only [L]
  rw [ContinuousLinearMap.comp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hH,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]

theorem integral_facetSimilarity (e : A ≃ₗᵢ[ℝ] B) (c : B) {H : ℝ} (hH : 0 ≤ H)
    (g : B → ℝ) :
    (∫ p : A, g (c + e (H • p))) =
      (H ^ finrank ℝ A)⁻¹ * ∫ q : B, g q := by
  have h := Measure.integral_comp_smul_of_nonneg
    (volume : Measure A) (fun p : A => g (c + e p)) H (hR := hH)
  change (∫ p : A, g (c + e (H • p))) =
    (H ^ finrank ℝ A)⁻¹ * ∫ p : A, g (c + e p) at h
  rw [h, e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun q : B => g (c + q)), integral_add_left_eq_self]

theorem fderiv_energy_facetSimilarity (e : A ≃ₗᵢ[ℝ] B) (c : B)
    {H : ℝ} (hH : 0 < H) (hd : 2 ≤ finrank ℝ A)
    {f : B → ℝ} (hf : ContDiff ℝ 1 f) :
    H ^ (finrank ℝ A - 2) *
        (∫ p : A, ‖fderiv ℝ (fun x : A => f (c + e (H • x))) p‖ ^ 2) =
      ∫ q : B, ‖fderiv ℝ f q‖ ^ 2 := by
  simp_rw [norm_fderiv_facetSimilarity e c hH.le hf, mul_pow]
  rw [integral_const_mul, integral_facetSimilarity e c hH.le (fun q => ‖fderiv ℝ f q‖ ^ 2)]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd,
    mul_inv_cancel₀ (pow_ne_zero _ hH.ne'), one_mul]

end RitzMain.Analysis.Sobolev
