import RitzMain.Realization.LevelRayEstimates
import RitzMain.Realization.C2DefiningFunctionDerivativeControl

/-! Uniform affine rays through a fixed boundary collar. The direction is
the checked ambient Lipschitz extension of the actual outward normal. -/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E}

structure C2LevelRayData (Ω : Set E) (hC2 : HasOneSidedC2Boundary Ω) where
  ρ : E → ℝ
  ρ_smooth : ContDiff ℝ 2 ρ
  ρ_support : HasCompactSupport ρ
  ρLip : ℝ≥0
  ρ_lip : LipschitzWith ρLip ρ
  derivativeLip : ℝ≥0
  derivative_lip : LipschitzWith derivativeLip (fderiv ℝ ρ)
  W : E → E
  WLip : ℝ≥0
  WBound : ℝ≥0
  W_lip : LipschitzWith WLip W
  W_bound : ∀ x, ‖W x‖ ≤ (WBound : ℝ)
  W_eq_normal : EqOn W hC2.unitNormal (frontier Ω)
  outerRadius : ℝ
  innerRadius : ℝ
  timeRadius : ℝ
  outer_pos : 0 < outerRadius
  inner_pos : 0 < innerRadius
  time_pos : 0 < timeRadius
  inner_le_outer_half : innerRadius ≤ outerRadius / 2
  signs : ∀ x ∈ thickening outerRadius (frontier Ω),
    (ρ x < 0 ↔ x ∈ Ω) ∧ (ρ x = 0 ↔ x ∈ frontier Ω) ∧ (0 < ρ x ↔ x ∉ closure Ω)
  ray_mem : ∀ x ∈ thickening innerRadius (frontier Ω), ∀ t : ℝ, |t| ≤ timeRadius →
    levelRay W x t ∈ thickening outerRadius (frontier Ω)
  ray_derivative_lower : ∀ x ∈ thickening innerRadius (frontier Ω), ∀ t : ℝ, |t| ≤ timeRadius →
    (1 / 2 : ℝ) ≤ fderiv ℝ ρ (levelRay W x t) (W x)

theorem HasOneSidedC2Boundary.exists_C2LevelRayData (hC2 : HasOneSidedC2Boundary Ω)
    (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω)) :
    Nonempty (C2LevelRayData Ω hC2) := by
  have hF : IsCompact (frontier Ω) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨ρ, R, L, hρ, hS, hR, hL, hSigns, hNormal⟩ :=
    hC2.exists_compact_C2_definingFunction_with_derivative_control hΩ hcompact
  obtain ⟨L₀, hL₀⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hS hρ (by norm_num)
  obtain ⟨W, K, M, hWN, hW, hM, _, _⟩ := hC2.exists_ambient_normal_field hΩ hF
  let U := {x : E | (3 / 4 : ℝ) < fderiv ℝ ρ x (W x)}
  have hU : IsOpen U := isOpen_lt continuous_const
    ((hρ.continuous_fderiv (by norm_num)).clm_apply hW.continuous)
  have hFU : frontier Ω ⊆ U := by
    intro x hx
    change (3 / 4 : ℝ) < fderiv ℝ ρ x (W x)
    rw [hWN hx]
    exact (by norm_num : (3 / 4 : ℝ) < 1).trans_le (hNormal x hx)
  obtain ⟨δ, hδ, hδU⟩ := hF.exists_thickening_subset_open hU hFU
  let r := min (R / 2) δ
  let a := min (R / (4 * ((M : ℝ) + 1))) (1 / (4 * ((L : ℝ) * (M : ℝ) ^ 2 + 1)))
  have hr : 0 < r := lt_min (half_pos hR) hδ
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hShift (x : E) (t : ℝ) :
      dist (levelRay W x t) x = |t| * ‖W x‖ := by
    rw [dist_eq_norm, levelRay, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  refine ⟨{
    ρ := ρ
    ρ_smooth := hρ
    ρ_support := hS
    ρLip := L₀
    ρ_lip := hL₀
    derivativeLip := L
    derivative_lip := hL
    W := W
    WLip := K
    WBound := M
    W_lip := hW
    W_bound := hM
    W_eq_normal := hWN
    outerRadius := R
    innerRadius := r
    timeRadius := a
    outer_pos := hR
    inner_pos := hr
    time_pos := ha
    inner_le_outer_half := min_le_left _ _
    signs := fun x hx => by
      obtain ⟨hin, hzero, hout, _⟩ :=
        hSigns x (thickening_subset_cthickening _ _ hx)
      exact ⟨hin, hzero, hout⟩
    ray_mem := ?_
    ray_derivative_lower := ?_ }⟩
  · intro x hx t ht
    obtain ⟨z, hz, hDist⟩ := mem_thickening_iff.mp hx
    apply mem_thickening_iff.mpr
    refine ⟨z, hz, ?_⟩
    have hTime : |t| ≤ R / (4 * ((M : ℝ) + 1)) := ht.trans (min_le_left _ _)
    have hT := (le_div_iff₀ (by positivity : 0 < 4 * ((M : ℝ) + 1))).mp hTime
    have hShiftBound : |t| * (M : ℝ) ≤ R / 4 := by nlinarith [abs_nonneg t]
    have hXDist : dist x z < R / 2 := hDist.trans_le (min_le_left _ _)
    have hTri := dist_triangle (levelRay W x t) x z
    rw [hShift] at hTri
    linarith [mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t)]
  · intro x hx t ht
    have hxu : x ∈ U := hδU (thickening_mono (min_le_right (R / 2) δ) (frontier Ω) hx)
    have hEval₀ : (3 / 4 : ℝ) < fderiv ℝ ρ x (W x) := hxu
    have hTime : |t| ≤ 1 / (4 * ((L : ℝ) * (M : ℝ) ^ 2 + 1)) :=
      ht.trans (min_le_right _ _)
    have hT := (le_div_iff₀ (by positivity : 0 < 4 * ((L : ℝ) * (M : ℝ) ^ 2 + 1))).mp hTime
    have hTimeBound : (L : ℝ) * |t| * (M : ℝ) ^ 2 ≤ 1 / 4 := by
      nlinarith [abs_nonneg t]
    let A := fderiv ℝ ρ (levelRay W x t) - fderiv ℝ ρ x
    have hDiff : ‖A‖ ≤ (L : ℝ) * (|t| * (M : ℝ)) := by
      have h := hL.dist_le_mul (levelRay W x t) x
      rw [dist_eq_norm, hShift] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t)) L.coe_nonneg)
    have hEval : |fderiv ℝ ρ (levelRay W x t) (W x) - fderiv ℝ ρ x (W x)| ≤ 1 / 4 := by
      calc
        _ = ‖A (W x)‖ := by simp [A, Real.norm_eq_abs]
        _ ≤ ‖A‖ * ‖W x‖ := A.le_opNorm _
        _ ≤ ((L : ℝ) * (|t| * (M : ℝ))) * (M : ℝ) :=
          mul_le_mul hDiff (hM x) (norm_nonneg _) (by positivity)
        _ = (L : ℝ) * |t| * (M : ℝ) ^ 2 := by ring
        _ ≤ _ := hTimeBound
    linarith [(abs_le.mp hEval).1]

end RitzMain.Geometry
