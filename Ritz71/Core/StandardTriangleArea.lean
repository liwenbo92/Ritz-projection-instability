import Ritz71.Core.RationalGeometry

/-! The actual Lebesgue area of the closed standard right triangle. -/
noncomputable section
set_option autoImplicit false
namespace Ritz71.TriangleArea
open Set MeasureTheory
open scoped ENNReal

def productTriangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
def standardTriangle : Set E2 := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}
def standardPoints : Fin 3 → E2 := ![0, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

theorem measurable_productTriangle : MeasurableSet productTriangle := by
  unfold productTriangle
  measurability

theorem measurable_standardTriangle : MeasurableSet standardTriangle := by
  unfold standardTriangle
  measurability

theorem productTriangle_slice (x : ℝ) :
    Prod.mk x ⁻¹' productTriangle = if x ∈ Icc (0 : ℝ) 1 then Icc 0 (1 - x) else ∅ := by
  split_ifs with hx
  · ext y
    simp only [mem_preimage, productTriangle, mem_setOf_eq, mem_Icc]
    constructor
    · intro h
      exact ⟨h.2.1, by linarith [h.2.2]⟩
    · intro h
      exact ⟨hx.1, h.1, by linarith [h.2]⟩
  · ext y
    simp only [mem_preimage, productTriangle, mem_setOf_eq, mem_empty_iff_false, iff_false]
    intro h
    apply hx
    exact ⟨h.1, by linarith [h.2.1, h.2.2]⟩

theorem productTriangle_volume : volume productTriangle = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurable_productTriangle]
  simp_rw [productTriangle_slice]
  have hs : (fun x : ℝ => volume (if x ∈ Icc (0 : ℝ) 1 then Icc 0 (1 - x) else ∅)) =
      (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx, Real.volume_Icc]
  rw [hs, lintegral_indicator measurableSet_Icc]
  have hi : IntegrableOn (fun x : ℝ => 1 - x) (Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_nonneg.mpr hx.2)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hid : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hc hid]
  norm_num [integral_id]

theorem standardTriangle_volume : volume standardTriangle = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hp := (volume_preserving_finTwoArrow ℝ).measure_preimage measurable_productTriangle.nullMeasurableSet
  have he := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    measurable_standardTriangle.nullMeasurableSet
  have hs : (WithLp.toLp 2) ⁻¹' standardTriangle =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ)) ⁻¹' productTriangle := by
    ext x
    rfl
  rw [hs, hp] at he
  exact he.symm.trans productTriangle_volume

theorem standardTriangle_convex : Convex ℝ standardTriangle := by
  intro x hx y hy a b ha hb hab
  have hx0 := hx.1
  have hx1 := hx.2.1
  have hx2 := hx.2.2
  have hy0 := hy.1
  have hy1 := hy.2.1
  have hy2 := hy.2.2
  change 0 ≤ a * x 0 + b * y 0 ∧ 0 ≤ a * x 1 + b * y 1 ∧
    (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0),
    add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]

theorem standardTriangle_eq_convexHull : standardTriangle = convexHull ℝ (range standardPoints) := by
  apply Subset.antisymm
  · intro x hx
    apply mem_convexHull_of_exists_fintype
      (![1 - x 0 - x 1, x 0, x 1] : Fin 3 → ℝ) standardPoints
    · intro i
      fin_cases i
      · change 0 ≤ 1 - x 0 - x 1
        linarith [hx.2.2]
      · exact hx.1
      · exact hx.2.1
    · rw [Fin.sum_univ_three]
      change (1 - x 0 - x 1) + x 0 + x 1 = 1
      ring
    · intro i
      exact mem_range_self i
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_three, standardPoints]
  · apply convexHull_min _ standardTriangle_convex
    rintro x ⟨i,rfl⟩
    fin_cases i <;> norm_num [standardPoints, standardTriangle]

end Ritz71.TriangleArea
