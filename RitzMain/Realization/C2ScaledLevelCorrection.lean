import RitzMain.Realization.C2InwardScalarCorrection

/-! Value errors of order H² and Lipschitz errors of order H yield an
actual collar displacement of the same orders, with exact level matching. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry
namespace C2LevelRayData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {hC2 : HasOneSidedC2Boundary Ω}

theorem exists_scaled_level_correction (D : C2LevelRayData Ω hC2)
    (A B L : ℝ≥0) (hAB : B < A) :
    ∃ (P Q H₀ : ℝ≥0), 0 < H₀ ∧ ∀ H : ℝ≥0, 0 < H → H ≤ H₀ → ∀ ε : E → ℝ,
      LipschitzOnWith (L * H) ε D.outerSet →
      (∀ x ∈ D.outerSet, |ε x| ≤ (↑(B * H ^ 2) : ℝ)) →
      ∃ g : E → E, LipschitzOnWith (Q * H) g D.innerSet ∧
        (∀ x ∈ D.innerSet, ‖g x‖ ≤ (↑(P * H ^ 2) : ℝ)) ∧
        (∀ x ∈ D.innerSet, x + g x ∈ D.outerSet ∧
          D.ρ (x + g x) + ε (x + g x) + (↑(A * H ^ 2) : ℝ) = D.ρ x) ∧
        ∀ x ∈ frontier Ω, ∀ θ : ℝ, 0 < θ → θ ≤ 1 → x + θ • g x ∈ Ω := by
  let a₀ := 4 * (A + B)
  let C := D.derivativeLip * D.WBound + D.ρLip * D.WLip
  let K := 4 * (a₀ * C + L * (1 + a₀ * D.WLip))
  let P := a₀ * D.WBound
  let Q := K * D.WBound + a₀ * D.WLip
  let T := Real.toNNReal (D.timeRadius / ((a₀ : ℝ) + 1))
  let J := 4 * (L * D.WBound + 1)
  let H₀ := min 1 (min T J⁻¹)
  have hTime := D.time_pos
  have hTc : (T : ℝ) = D.timeRadius / ((a₀ : ℝ) + 1) := Real.coe_toNNReal _ (by positivity)
  have hT : 0 < T := by
    change (0 : ℝ) < (T : ℝ)
    rw [hTc]
    positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  refine ⟨P, Q, H₀, lt_min zero_lt_one (lt_min hT (inv_pos.mpr hJ)), ?_⟩
  intro H hH hH₀ ε hε hB
  have hH1 : H ≤ 1 := hH₀.trans (min_le_left _ _)
  have hH2 : H ^ 2 ≤ H := by
    simpa only [pow_two, mul_one] using mul_le_mul_right hH1 H
  have hHtime : (H : ℝ) ≤ D.timeRadius / ((a₀ : ℝ) + 1) := by
    rw [← hTc]
    exact hH₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hHsmall : H ≤ J⁻¹ := hH₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  let a := 4 * (A * H ^ 2 + B * H ^ 2)
  have ha : a = a₀ * H ^ 2 := by dsimp only [a, a₀]; ring
  have haH : a ≤ a₀ * H := by rw [ha]; exact mul_le_mul_right hH2 _
  have ha₀ : a ≤ a₀ := haH.trans (by simpa only [mul_one] using mul_le_mul_right hH1 a₀)
  have hWindow : (a : ℝ) ≤ D.timeRadius := by
    have hTa := (le_div_iff₀ (by positivity : 0 < (a₀ : ℝ) + 1)).mp hHtime
    have hA : (a : ℝ) ≤ (a₀ : ℝ) * (H : ℝ) := by exact_mod_cast haH
    nlinarith [H.coe_nonneg]
  have hSmall : (↑((L * H) * D.WBound) : ℝ) ≤ 1 / 4 := by
    have hJH : J * H ≤ 1 := (mul_le_mul_right hHsmall J).trans_eq (mul_inv_cancel₀ hJ.ne')
    have h := (show ((J * H : ℝ≥0) : ℝ) ≤ 1 by exact_mod_cast hJH)
    simp only [J, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_one] at h ⊢
    nlinarith [H.coe_nonneg]
  obtain ⟨r, hrLip, hrEq, hrIn⟩ := D.exists_inward_scalar_correction ε hε hB
    (mul_lt_mul_of_pos_right hAB (pow_pos hH _)) hWindow hSmall
  have hrLip' : LipschitzOnWith (K * H) r D.innerSet := hrLip.weaken (show
      4 * (a * C + L * H * (1 + a * D.WLip)) ≤ K * H from calc
        _ ≤ 4 * ((a₀ * H) * C + L * H * (1 + a₀ * D.WLip)) := by gcongr
        _ = _ := by dsimp only [K]; ring)
  let g (x : E) := r x • D.W x
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hEq : g x - g y = (r x - r y) • D.W x + r y • (D.W x - D.W y) := by
      dsimp only [g]
      simp only [sub_smul, smul_sub]
      abel
    have hDiffR : |r x - r y| ≤ (K : ℝ) * (H : ℝ) * dist x y := by
      simpa only [Real.dist_eq, NNReal.coe_mul] using hrLip'.dist_le_mul x hx y hy
    have hDiffW : ‖D.W x - D.W y‖ ≤ (D.WLip : ℝ) * dist x y := by
      simpa only [dist_eq_norm] using D.W_lip.norm_sub_le x y
    have haH' : (a : ℝ) ≤ (a₀ : ℝ) * (H : ℝ) := by exact_mod_cast haH
    rw [dist_eq_norm (g x) (g y), hEq]
    calc
      _ ≤ ‖(r x - r y) • D.W x‖ + ‖r y • (D.W x - D.W y)‖ := norm_add_le _ _
      _ ≤ ((K : ℝ) * (H : ℝ) * dist x y) * (D.WBound : ℝ) +
          (a : ℝ) * ((D.WLip : ℝ) * dist x y) := by
        simp only [norm_smul, Real.norm_eq_abs]
        exact add_le_add
          (mul_le_mul hDiffR (D.W_bound x) (norm_nonneg _) (by positivity))
          (mul_le_mul (hrEq y hy).1 hDiffW (norm_nonneg _) a.coe_nonneg)
      _ ≤ ((K : ℝ) * (H : ℝ) * dist x y) * (D.WBound : ℝ) +
          ((a₀ : ℝ) * (H : ℝ)) * ((D.WLip : ℝ) * dist x y) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right haH' (by positivity))
      _ = _ := by simp only [Q, NNReal.coe_add, NNReal.coe_mul]; ring
  · intro x hx
    simp only [g, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (a : ℝ) * (D.WBound : ℝ) :=
        mul_le_mul (hrEq x hx).1 (D.W_bound x) (norm_nonneg _) a.coe_nonneg
      _ = _ := by rw [ha]; simp only [P, NNReal.coe_mul, NNReal.coe_pow]; ring
  · intro x hx
    exact ⟨D.ray_mem x hx _ ((hrEq x hx).1.trans hWindow), (hrEq x hx).2⟩
  · intro x hx θ hθ hθ'
    simpa only [g, levelRay, smul_smul] using hrIn x hx θ hθ hθ'

end C2LevelRayData
end RitzMain.Geometry
