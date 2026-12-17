import RitzPk.PolyV5Lebesgue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

open scoped Convolution
open ContinuousLinearMap MeasureTheory.Measure
variable {w : V → ℝ}

def excess (w : V → ℝ) (a h : ℝ) (y : V) :=
  max (h * |w y| - a) 0 / (h^2 * mass)

theorem excess_bound {a : ℝ} (ha : 0 < a) (h : ℝ) (y : V) :
    ‖excess w a h y‖ ≤ w y ^ 2 / (a * mass) := by
  have hm := mass_pos
  have hnn : 0 ≤ excess w a h y := div_nonneg (le_max_right _ _) (by positivity)
  rw [Real.norm_of_nonneg hnn,excess]
  by_cases h0 : h = 0
  · rw [h0]; simp; positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    ← mul_assoc,← mul_assoc,mul_le_mul_iff_left₀ hm]
  rcases le_total (h * |w y| - a) 0 with he|he
  · rw [max_eq_right he,zero_mul]; positivity
  rw [max_eq_left he]
  have hp : 0 ≤ h * |w y| := by linarith
  have h1 : max (h * |w y| - a) 0 * a ≤ (h*|w y|)^2 := by
    rw [max_eq_left he,pow_two]
    exact mul_le_mul (by linarith) (by linarith) ha.le hp
  rw [max_eq_left he,mul_pow,sq_abs,mul_comm (h ^ 2)] at h1
  exact h1

theorem excess_small (hw : LocallyIntegrable w volume) (h2 : Integrable (fun y => w y ^ 2))
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Integrable (excess w a h) ∧ (∫ y, excess w a h y) ≤ a := by
  have hm (h : ℝ) : AEStronglyMeasurable (excess w a h) volume := by
    have he := hw.aestronglyMeasurable.aemeasurable
    unfold excess
    exact (show AEMeasurable _ volume from by fun_prop).aestronglyMeasurable
  have hb := h2.div_const (a * mass)
  have hlim : Tendsto (fun h => ∫ y, excess w a h y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : ∀ᵐ y ∂volume, Tendsto (fun h => excess w a h y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      filter_upwards with y
      apply tendsto_const_nhds.congr'
      have ht : Tendsto (fun h : ℝ => h * |w y|) (𝓝[>] 0) (𝓝 (0 * |w y|)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
      filter_upwards [ht.eventually (gt_mem_nhds (by simpa using ha : 0 * |w y| < a))] with h hh
      simp [excess,max_eq_right (sub_nonpos.mpr hh.le)]
    simpa using tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
      (Eventually.of_forall fun h => Eventually.of_forall (excess_bound ha h)) hb ht
  filter_upwards [hlim.eventually (ge_mem_nhds ha)] with h hh
  exact ⟨hb.mono' (hm h) (Eventually.of_forall (excess_bound ha h)),hh⟩

theorem conv_small (hw : LocallyIntegrable w volume) (h2 : Integrable (fun y => w y ^ 2))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, h * |conv w (rho h) x| ≤ ε := by
  let a := ε/2
  have ha : 0 < a := half_pos he
  filter_upwards [excess_small hw h2 ha,self_mem_nhdsWithin] with h hsmall hh
  change 0 < h at hh
  intro x
  have hc := rho_compact hh
  have hr := (rho_smooth h).continuous
  have hi : Integrable (fun y => rho h (x-y)) :=
    (hr.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_homeomorph (Homeomorph.subLeft x))
  have hw' := conv_int hw hc hr x
  rw [conv_eq]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) hh.le).trans ?_
  rw [← integral_const_mul]
  refine (integral_mono (hw'.abs.const_mul h) ((hi.const_mul a).add hsmall.1) ?_).trans ?_
  · intro y
    simp only [Pi.add_apply,abs_mul,abs_of_nonneg (rho_nn _ _)]
    have hd := mul_le_mul_of_nonneg_right (le_max_left (h * |w y| - a) 0) (rho_nn h (x-y))
    have hm := mul_le_mul_of_nonneg_left (rho_le h (x-y)) (le_max_right (h * |w y| - a) 0)
    unfold excess
    rw [← mul_div_assoc,mul_one] at hm
    linarith
  · simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul a) hsmall.1,integral_const_mul,integral_sub_left_eq_self,
      rho_int hh,mul_one]
    exact (add_le_add_right hsmall.2 a).trans (by unfold a; linarith)

end RitzPk.PlanarV5.Regular
