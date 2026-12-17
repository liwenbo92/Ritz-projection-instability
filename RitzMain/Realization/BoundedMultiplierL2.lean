import RitzMain.Analysis.H01Closure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Strong L² convergence under bounded scalar multiplication. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Filter
open scoped ENNReal Topology

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eLpNorm_two_smul_fixed_tendsto_zero
    (a : ℕ → α → ℝ) (g : α → F) (hg : MemLp g 2 μ)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (a n • g) 2 μ) atTop (𝓝 0) := by
  have hfin : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ≠ ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hg.2
    simpa using h.ne
  have hInt : Tendsto (fun n => ∫⁻ x, ‖a n x • g x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence'
        (μ := μ) (F := fun n x => ‖a n x • g x‖ₑ ^ (2 : ℝ))
        (f := fun _ => 0) (fun x => ‖g x‖ₑ ^ (2 : ℝ))
        (fun n => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable ((ha n).smul hg.1).enorm)
        (fun n => by
          filter_upwards [hb n] with x hx
          apply ENNReal.rpow_le_rpow _ (by norm_num)
          change (‖a n x • g x‖₊ : ℝ≥0∞) ≤ ‖g x‖₊
          apply ENNReal.coe_le_coe.mpr
          apply NNReal.coe_le_coe.mp
          change ‖a n x • g x‖ ≤ ‖g x‖
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) hx)
        hfin
        (by
          filter_upwards [hlim] with x hx
          have h := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp
            ((hx.smul tendsto_const_nhds).enorm : Tendsto
              (fun n => ‖a n x • g x‖ₑ) atTop (𝓝 ‖(0 : ℝ) • g x‖ₑ))
          simpa [Function.comp_def] using h))
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞))
    (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  have h := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).continuousAt.tendsto.comp hInt
  simpa [Function.comp_def] using h

theorem eLpNorm_two_smul_sub_tendsto
    (a : ℕ → α → ℝ) (b : α → ℝ) (g : ℕ → α → F) (h : α → F)
    (hh : MemLp h 2 μ)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (hb : AEStronglyMeasurable b μ)
    (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hab : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ 1 ∧ ‖a n x - b x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    (hstrong : Tendsto (fun n => eLpNorm (g n - h) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (a n • g n - b • h) 2 μ) atTop (𝓝 0) := by
  have hfixed := eLpNorm_two_smul_fixed_tendsto_zero (fun n => a n - b) h hh
    (fun n => (ha n).sub hb) (fun n => (hab n).mono fun _ hx => hx.2) (by
      filter_upwards [hlim] with x hx
      simpa only [Pi.sub_apply, sub_self] using hx.sub_const (b x))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => eLpNorm (g n - h) 2 μ +
      eLpNorm ((a n - b) • h) 2 μ) atTop (𝓝 0) by simpa using hstrong.add hfixed)
    (fun _ => bot_le)
  intro n
  change eLpNorm (a n • g n - b • h) 2 μ ≤
    eLpNorm (g n - h) 2 μ + eLpNorm ((a n - b) • h) 2 μ
  rw [show a n • g n - b • h = a n • (g n - h) + (a n - b) • h by
    ext x
    simp only [Pi.sub_apply, Pi.add_apply, smul_sub, sub_smul]
    abel]
  refine (eLpNorm_add_le ((ha n).smul ((hg n).sub hh.1)) (((ha n).sub hb).smul hh.1)
    (by norm_num)).trans (add_le_add ?_ le_rfl)
  apply eLpNorm_mono_ae
  filter_upwards [hab n] with x hx
  change ‖a n x • (g n x - h x)‖ ≤ ‖g n x - h x‖
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hx.1

end RitzMain.Analysis.Sobolev
