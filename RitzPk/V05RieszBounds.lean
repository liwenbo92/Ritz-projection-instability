import RitzPk.V05Riesz
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {K : Set V}

theorem affine_riesz_area (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {z : V} (hz : z ∈ K) :
    ∃ δ : P, (∀ p : P, (∫ x in K, δ x * p x) = p z) ∧
      volume.real K * (∫ x in K, (δ x)^2) ≤ 64 ∧
      (∀ x ∈ K, volume.real K * |δ x| ≤ 64) ∧ (∫ x in K, |δ x|) ≤ 64 := by
  obtain ⟨δ,hδ⟩ := affine_riesz hK hc hi z
  have hv := area_pos hK hi
  have he := hδ δ
  simp_rw [← sq] at he
  have hl := affine_inverse hK hc δ hz
  rw [he] at hl
  have h0 : 0 ≤ δ z := he ▸ (setIntegral_nonneg hK.measurableSet (fun x _ => sq_nonneg (δ x)))
  have h1 : volume.real K * δ z ≤ 64 := by
    rcases h0.eq_or_lt with h|h
    · rw [← h,mul_zero]; norm_num
    exact le_of_mul_le_mul_right (by linarith) h
  have h2 (x) (hx : x ∈ K) : volume.real K * |δ x| ≤ 64 := by
    have h := affine_inverse hK hc δ hx
    rw [he] at h
    have hsq : (volume.real K * |δ x|)^2 ≤ (64:ℝ)^2 := by
      rw [mul_pow,sq_abs]
      linarith [mul_le_mul_of_nonneg_left h hv.le]
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_pos (by norm_num)))
  refine ⟨δ,hδ,he.symm ▸ h1,h2,?_⟩
  have hle := setIntegral_mono_on (μ:=volume)
    (δ.continuous_of_finiteDimensional.abs.continuousOn.integrableOn_compact hK)
    (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
    (fun x hx => (le_div_iff₀' hv).mpr (h2 x hx))
  rwa [setIntegral_const,smul_eq_mul,mul_div_cancel₀ _ hv.ne'] at hle

def unitArea : ℝ := volume.real (ball (0:V) 1)

theorem area_unit_pos : 0 < unitArea :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem area_shape (hK : IsCompact K) (hne : K.Nonempty) {κ : ℝ}
    (hr : 0 < physicalInradius K) (hk : diam K / physicalInradius K ≤ κ) :
    diam K ^ 2 * unitArea ≤ (2*κ)^2 * volume.real K := by
  have hp := (div_le_iff₀ hr).mp hk
  have hkn : 0 ≤ κ := (div_nonneg diam_nonneg hr.le).trans hk
  obtain ⟨r,⟨_,c,hc⟩,hl⟩ := exists_lt_of_lt_csSup (inscribedRadii_nonempty hne) (half_lt_self hr)
  change physicalInradius K / 2 < r at hl
  have hle : r^2 * unitArea ≤ volume.real K := by
    have h := measureReal_mono (μ:=volume) hc hK.measure_lt_top.ne
    rw [Measure.addHaar_real_closedBall _ _ (by linarith : 0 ≤ r)] at h
    simpa [E,unitArea] using h
  have hs : diam K ≤ 2*κ*r := by nlinarith [mul_le_mul_of_nonneg_left hl.le hkn]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ diam_nonneg hs 2) area_unit_pos.le)
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

end RitzPk.PlanarV5
