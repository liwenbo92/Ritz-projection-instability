import RitzMain.Realization.PerturbedGraphCoordinates

/-! A small physical displacement preserves the side of a graph after the
tangential coordinate is matched. -/

set_option autoImplicit false
noncomputable section
open InnerProductSpace
open scoped NNReal

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Here (w) is the old displacement from the matched graph point, (v) is
the displaced vertical vector and (b) is the change in the old height.
The condition on the Lipschitz constant is the same as for tangent inversion. -/
theorem vertical_sign_iff_of_nearIdentity {n : E} (hn : ‖n‖ = 1)
    {M k : ℝ≥0} (hk : k < 1) (hsmall : k * graphParameterFactor M < 1)
    {v w : E} {b : ℝ} (hv : tangentProjection n hn v = 0)
    (hnear : ‖v - w‖ ≤ (k : ℝ) * ‖w‖)
    (hb : |b| ≤ (M : ℝ) * ‖tangentProjection n hn w‖) :
    inner ℝ n v < 0 ↔ inner ℝ n w - b < 0 := by
  by_cases hw : w = 0
  · have hv0 : v = 0 := norm_le_zero_iff.mp (by simpa [hw] using hnear)
    have hb0 : b = 0 := abs_eq_zero.mp
      (le_antisymm (by simpa [hw] using hb) (abs_nonneg _))
    simp [hv0, hw, hb0]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hk' : (k : ℝ) < 1 := hk
  have hnear' : ‖v - w‖ < ‖w‖ := hnear.trans_lt (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hk' hwpos)
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnear'
  rw [norm_sub_sq_real] at hsq
  have hinner : 0 < inner ℝ v w := by nlinarith [sq_nonneg ‖v‖]
  have hvrep : (inner ℝ n v) • n = v := by
    simpa only [hv, ZeroMemClass.coe_zero, zero_add] using tangentProjection_add_normal n hn v
  have hprod : 0 < inner ℝ n v * inner ℝ n w := by
    rw [← real_inner_smul_left, hvrep]
    exact hinner
  have hp : ‖tangentProjection n hn w‖ ≤ (k : ℝ) * ‖w‖ := by
    have hp' := tangentProjection_norm_le n hn (v - w)
    rw [map_sub, hv, zero_sub, norm_neg] at hp'
    exact hp'.trans hnear
  have hpsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hp
  rw [mul_pow] at hpsq
  have hsmall' : (k : ℝ) * (graphParameterFactor M : ℝ) < 1 := by exact_mod_cast hsmall
  have hsmallsq := (sq_lt_sq₀ (by positivity) zero_le_one).2 hsmall'
  rw [mul_pow, graphParameterFactor_sq, one_pow] at hsmallsq
  have ht : (1 + (M : ℝ) ^ 2) * ‖tangentProjection n hn w‖ ^ 2 < ‖w‖ ^ 2 := calc
    _ ≤ (1 + (M : ℝ) ^ 2) * ((k : ℝ) ^ 2 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hpsq (by positivity)
    _ = ((k : ℝ) ^ 2 * (1 + (M : ℝ) ^ 2)) * ‖w‖ ^ 2 := by ring
    _ < 1 * ‖w‖ ^ 2 := mul_lt_mul_of_pos_right hsmallsq (pow_pos hwpos _)
    _ = _ := one_mul _
  have hbsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hb
  simp only [sq_abs, mul_pow] at hbsq
  have habs : |b| < |inner ℝ n w| := by
    apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    simp only [sq_abs]
    rw [norm_sq_eq_tangent_normal n hn w] at ht
    nlinarith
  rcases mul_pos_iff.mp hprod with ⟨hpos, hpos'⟩ | ⟨hneg, hneg'⟩
  · rw [abs_of_pos hpos'] at habs
    exact iff_of_false (not_lt_of_ge hpos.le) (by linarith [le_abs_self b])
  · rw [abs_of_neg hneg'] at habs
    exact iff_of_true hneg (by linarith [neg_abs_le b])

end RitzMain.Geometry
