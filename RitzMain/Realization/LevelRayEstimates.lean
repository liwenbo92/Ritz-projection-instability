import RitzMain.Realization.StableMonotoneRoot
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative lower slope and parameter variation for affine rays.
Only the value and Lipschitz errors of the nonsmooth approximate level
function enter these estimates. -/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def levelRay (W : E → E) (x : E) (t : ℝ) : E := x + t • W x

theorem levelRay_dist_le (W : E → E) {K : ℝ≥0} (hW : LipschitzWith K W)
    (x y : E) (t : ℝ) :
    dist (levelRay W x t) (levelRay W y t) ≤ (1 + |t| * (K : ℝ)) * dist x y := by
  have hEq : levelRay W x t - levelRay W y t = (x - y) + t • (W x - W y) := by
    simp only [levelRay, smul_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, hEq]
  calc
    _ ≤ ‖x - y‖ + ‖t • (W x - W y)‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + |t| * ((K : ℝ) * ‖x - y‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hW.norm_sub_le x y) (abs_nonneg _))
    _ = _ := by ring

theorem lower_slope_along_levelRay {ρ : E → ℝ} (hρ : Differentiable ℝ ρ)
    (W : E → E) (x : E) {a μ : ℝ}
    (hDeriv : ∀ t ∈ Icc (-a) a, μ ≤ fderiv ℝ ρ (levelRay W x t) (W x))
    {s t : ℝ} (hs : s ∈ Icc (-a) a) (ht : t ∈ Icc (-a) a) (hst : s ≤ t) :
    μ * (t - s) ≤ ρ (levelRay W x t) - ρ (levelRay W x s) := by
  let f (u : ℝ) := ρ (levelRay W x u)
  have hd (u : ℝ) : HasDerivAt f (fderiv ℝ ρ (levelRay W x u) (W x)) u := by
    have hv : HasDerivAt (fun t : ℝ => t • W x) (W x) u := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id u).smul_const (W x)
    have hr : HasDerivAt (levelRay W x) (W x) u := hv.const_add x
    exact (hρ (levelRay W x u)).hasFDerivAt.comp_hasDerivAt u hr
  have hdiff : Differentiable ℝ f := fun u => (hd u).differentiableAt
  exact (convex_Icc (-a) a).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun u hu => by rw [(hd u).deriv]; exact hDeriv u (interior_subset hu)) s hs t ht hst

theorem lipschitzWith_translated_difference {ρ : E → ℝ}
    (hρ : Differentiable ℝ ρ) {L : ℝ≥0} (hD : LipschitzWith L (fderiv ℝ ρ)) (v : E) :
    LipschitzWith (L * ‖v‖₊) (fun x => ρ (x + v) - ρ x) := by
  let f : E → ℝ := (fun x => ρ (x + v)) - ρ
  have hd (x : E) : HasFDerivAt f (fderiv ℝ ρ (x + v) - fderiv ℝ ρ x) x := by
    have hShift : HasFDerivAt (fun y : E => ρ (y + v)) (fderiv ℝ ρ (x + v)) x := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using!
        (hρ (x + v)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const v)
    exact hShift.sub (hρ x).hasFDerivAt
  change LipschitzWith (L * ‖v‖₊) f
  apply lipschitzWith_of_nnnorm_fderiv_le (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).fderiv]
  change ‖fderiv ℝ ρ (x + v) - fderiv ℝ ρ x‖ ≤ (L : ℝ) * ‖v‖
  simpa only [add_sub_cancel_left] using hD.norm_sub_le (x + v) x

theorem abs_levelRay_difference_sub_le {ρ : E → ℝ} (hρ : Differentiable ℝ ρ)
    {L L₀ K M : ℝ≥0} (hD : LipschitzWith L (fderiv ℝ ρ)) (hLip : LipschitzWith L₀ ρ)
    (W : E → E) (hW : LipschitzWith K W) (hNorm : ∀ x, ‖W x‖ ≤ (M : ℝ))
    (x y : E) (t : ℝ) :
    |(ρ (levelRay W x t) - ρ x) - (ρ (levelRay W y t) - ρ y)| ≤
      (|t| * ((L : ℝ) * (M : ℝ) + (L₀ : ℝ) * (K : ℝ))) * dist x y := by
  let v := t • W x
  let b := ρ (y + v) - ρ y
  have hx : |(ρ (levelRay W x t) - ρ x) - b| ≤
      ((L : ℝ) * (|t| * (M : ℝ))) * dist x y := by
    have hl := (lipschitzWith_translated_difference hρ hD v).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_mul] at hl
    change |(ρ (x + v) - ρ x) - b| ≤ ((L : ℝ) * ‖v‖) * dist x y at hl
    have hV : ‖v‖ ≤ |t| * (M : ℝ) := by
      simpa only [v, norm_smul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left (hNorm x) (abs_nonneg t)
    exact hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV L.coe_nonneg) dist_nonneg)
  have hy : |b - (ρ (levelRay W y t) - ρ y)| ≤
      ((L₀ : ℝ) * (|t| * (K : ℝ))) * dist x y := by
    have heq : (y + v) - levelRay W y t = t • (W x - W y) := by
      simp only [v, levelRay, smul_sub, add_sub_add_left_eq_sub]
    have hl := hLip.norm_sub_le (y + v) (levelRay W y t)
    have hDiff : b - (ρ (levelRay W y t) - ρ y) =
        ρ (y + v) - ρ (levelRay W y t) := by dsimp only [b]; ring
    rw [hDiff]
    rw [Real.norm_eq_abs, heq, norm_smul, Real.norm_eq_abs] at hl
    calc
      _ ≤ (L₀ : ℝ) * (|t| * ‖W x - W y‖) := hl
      _ ≤ (L₀ : ℝ) * (|t| * ((K : ℝ) * dist x y)) := by
        apply mul_le_mul_of_nonneg_left _ L₀.coe_nonneg
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
        rw [dist_eq_norm]
        exact hW.norm_sub_le x y
      _ = _ := by ring
  calc
    _ ≤ |(ρ (levelRay W x t) - ρ x) - b| + |b - (ρ (levelRay W y t) - ρ y)| :=
      abs_sub_le _ _ _
    _ ≤ ((L : ℝ) * (|t| * (M : ℝ))) * dist x y +
        ((L₀ : ℝ) * (|t| * (K : ℝ))) * dist x y := add_le_add hx hy
    _ = _ := by ring

def levelResidual (ρ ε : E → ℝ) (W : E → E) (x : E) (t : ℝ) : ℝ :=
  ρ (levelRay W x t) + ε (levelRay W x t) - ρ x

theorem abs_levelResidual_sub_le {ρ ε : E → ℝ} (hρ : Differentiable ℝ ρ)
    {L L₀ K M B : ℝ≥0} (hD : LipschitzWith L (fderiv ℝ ρ)) (hLip : LipschitzWith L₀ ρ)
    (W : E → E) (hW : LipschitzWith K W) (hNorm : ∀ x, ‖W x‖ ≤ (M : ℝ))
    {S : Set E} (hε : LipschitzOnWith B ε S) {x y : E} {t : ℝ}
    (hx : levelRay W x t ∈ S) (hy : levelRay W y t ∈ S) :
    |levelResidual ρ ε W x t - levelResidual ρ ε W y t| ≤
      (|t| * ((L : ℝ) * (M : ℝ) + (L₀ : ℝ) * (K : ℝ)) +
        (B : ℝ) * (1 + |t| * (K : ℝ))) * dist x y := by
  have hρR := abs_levelRay_difference_sub_le hρ hD hLip W hW hNorm x y t
  have hεR := hε.dist_le_mul _ hx _ hy
  rw [Real.dist_eq] at hεR
  have heq : levelResidual ρ ε W x t - levelResidual ρ ε W y t =
      ((ρ (levelRay W x t) - ρ x) - (ρ (levelRay W y t) - ρ y)) +
        (ε (levelRay W x t) - ε (levelRay W y t)) := by
    simp only [levelResidual]
    ring
  rw [heq]
  calc
    _ ≤ |(ρ (levelRay W x t) - ρ x) - (ρ (levelRay W y t) - ρ y)| +
        |ε (levelRay W x t) - ε (levelRay W y t)| := abs_add_le _ _
    _ ≤ (|t| * ((L : ℝ) * (M : ℝ) + (L₀ : ℝ) * (K : ℝ))) * dist x y +
        (B : ℝ) * ((1 + |t| * (K : ℝ)) * dist x y) :=
      add_le_add hρR (hεR.trans (mul_le_mul_of_nonneg_left
        (levelRay_dist_le W hW x y t) B.coe_nonneg))
    _ = _ := by ring

end RitzMain.Geometry
