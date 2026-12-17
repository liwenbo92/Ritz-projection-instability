import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth bounded scalar saturation by integrating a bump. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped ContDiff Interval

theorem exists_smooth_scalar_saturation {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ LipschitzWith 1 S ∧ S 0 = 0 ∧
      (∀ x, |S x| ≤ M + δ) ∧
      (∀ x, |x| ≤ M → S x = x ∧ deriv S x = 1) ∧
      (∀ x, 0 ≤ deriv S x ∧ deriv S x ≤ 1) := by
  let R := M + δ
  have hR : 0 < R := add_pos_of_nonneg_of_pos hM hδ
  let b : ContDiffBump (0 : ℝ) := ⟨M + δ / 2, R, by linarith, by dsimp [R]; linarith⟩
  let S (x : ℝ) := ∫ y in (0 : ℝ)..x, b y
  have hbC : Continuous (b : ℝ → ℝ) := b.continuous
  have hD (x : ℝ) : HasDerivAt S (b x) x := (hbC.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hDeriv : deriv S = (b : ℝ → ℝ) := funext fun x => (hD x).deriv
  have hSmooth : ContDiff ℝ ∞ S :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hD x).differentiableAt, hDeriv.symm ▸ b.contDiff⟩
  have hLip : LipschitzWith 1 S := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hD x).differentiableAt)
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖deriv S x‖ ≤ (1 : ℝ)
    rw [hDeriv, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact b.le_one
  have h0 : S 0 = 0 := by simp [S]
  have habs (x : ℝ) : |S x| ≤ |x| := by
    simpa only [Real.dist_eq, h0, sub_zero, NNReal.coe_one, one_mul] using hLip.dist_le_mul x 0
  have hOne (x : ℝ) (hx : |x| ≤ M) : b x = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx.trans (by dsimp [b]; linarith)
  have hOff (x : ℝ) (hx : R ≤ |x|) : b x = 0 := by
    apply b.zero_of_le_dist
    simpa only [Real.dist_eq, sub_zero] using hx
  refine ⟨S, hSmooth, hLip, h0, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : |x| ≤ R
    · exact (habs x).trans hx
    · have hcases : R < x ∨ x < -R := by
        by_contra! h
        exact hx (abs_le.mpr ⟨h.2, h.1⟩)
      rcases hcases with hxp | hxn
      · have hz : (∫ y in R..x, b y) = 0 := by
          calc
            (∫ y in R..x, b y) = ∫ _ in R..x, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro y hy
              rw [uIcc_of_le hxp.le] at hy
              exact hOff y (hy.1.trans (le_abs_self y))
            _ = 0 := by simp
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hbC.intervalIntegrable 0 R) (hbC.intervalIntegrable R x)
        rw [hz, add_zero] at hadd
        change S R = S x at hadd
        rw [← hadd]
        simpa only [abs_of_pos hR] using habs R
      · have hz : (∫ y in (-R)..x, b y) = 0 := by
          calc
            (∫ y in (-R)..x, b y) = ∫ _ in (-R)..x, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro y hy
              rw [uIcc_of_ge hxn.le] at hy
              exact hOff y ((le_neg_of_le_neg hy.2).trans (neg_le_abs y))
            _ = 0 := by simp
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hbC.intervalIntegrable 0 (-R)) (hbC.intervalIntegrable (-R) x)
        rw [hz, add_zero] at hadd
        change S (-R) = S x at hadd
        rw [← hadd]
        simpa only [abs_neg, abs_of_pos hR] using habs (-R)
  · intro x hx
    refine ⟨?_, (congrFun hDeriv x).trans (hOne x hx)⟩
    have hc : Set.EqOn (b : ℝ → ℝ) (fun _ => 1) (uIcc (0 : ℝ) x) := by
      intro y hy
      have hzero : (0 : ℝ) ∈ Icc (-M) M := ⟨neg_nonpos.mpr hM, hM⟩
      have hxy := uIcc_subset_Icc hzero (abs_le.mp hx) hy
      exact hOne y (abs_le.mpr hxy)
    unfold S
    rw [intervalIntegral.integral_congr hc]
    simp
  · intro x
    rw [hDeriv]
    exact ⟨b.nonneg, b.le_one⟩

end RitzMain.Analysis.Sobolev
