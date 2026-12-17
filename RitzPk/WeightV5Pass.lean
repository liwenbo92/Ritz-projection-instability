import RitzPk.WeightV5Miranda
import Mathlib.MeasureTheory.Function.Holder
import RitzPk.LocalClosure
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

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

variable {F : V → V}
local notation "e₀" => B (0 : Fin 2)
local notation "e₁" => B (1 : Fin 2)
local notation "μ" => volume.restrict (Ω : Set V)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

include P in
theorem multiplier (hf : Continuous f) :
    ∃ T : Lp W 2 μ →L[ℝ] Lp W 2 μ, ∀ v, T v =ᵐ[μ] fun x => f x • v x := by
  obtain ⟨b,hb⟩ := P.compact.exists_bound_of_continuousOn hf.continuousOn
  have hm : MemLp f ∞ μ := by
    apply memLp_top_of_bound hf.aestronglyMeasurable b
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hb x (subset_closure hx)
  let T := ContinuousLinearMap.lsmul ℝ ℝ (E:=W)
  refine ⟨T.holderL μ ∞ 2 2 (hm.toLp _),fun v => ?_⟩
  apply (T.coeFn_holder (r:=2) (hm.toLp _) v).trans
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]
  rfl

include P in
theorem weighted_tendsto {s : ℕ → Lp W 2 μ} {w : Lp W 2 μ} (z : V)
    (hl : Tendsto s atTop (𝓝 w)) :
    Tendsto (fun n => ∫ x in (Ω : Set V), ‖x-z‖^2 * ‖s n x‖^2) atTop
      (𝓝 (∫ x in (Ω : Set V), ‖x-z‖^2 * ‖w x‖^2)) := by
  obtain ⟨T,hT⟩ := P.multiplier (W:=W) (f:=fun x => ‖x-z‖) (by fun_prop)
  have he (v : Lp W 2 μ) : (∫ x in (Ω : Set V), ‖x-z‖^2 * ‖v x‖^2) = ‖T v‖^2 := by
    rw [LocalEnergy.lp_sq]
    apply integral_congr_ae
    filter_upwards [hT v] with x hx
    rw [hx,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow]
  simp only [he]
  exact (T.continuous.continuousAt.tendsto.comp hl).norm.pow 2

include P in
theorem weighted_scalar {s : ℕ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ} (z : V)
    (hl : Tendsto s atTop (𝓝 w)) :
    Tendsto (fun n => ∫ x in (Ω : Set V), ‖x-z‖^2 * (s n x)^2) atTop
      (𝓝 (∫ x in (Ω : Set V), ‖x-z‖^2 * (w x)^2)) := by
  simpa only [Real.norm_eq_abs,sq_abs] using P.weighted_tendsto z hl

theorem gradient_sq (u : H01 Ω) :
    (∫ x in (Ω : Set V), ‖H01_gradient Ω u x‖^2) = ‖H01_gradient Ω u‖^2 := by
  rw [LocalEnergy.lp_sq]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(H01_zero_outside Ω u.property).2] with x hx ho
  have h : H01_gradient Ω u x = 0 := hx ho
  simp [h]

theorem value_sq (u : H01 Ω) :
    (∫ x in (Ω : Set V), (H01_value Ω u x)^2) = ‖H01_value Ω u‖^2 := by
  rw [LocalEnergy.lp_sq]
  simp only [Real.norm_eq_abs,sq_abs]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(H01_zero_outside Ω u.property).1] with x hx ho
  have h : H01_value Ω u x = 0 := hx ho
  simp [h]

end Polygon

end RitzPk.PlanarV5.Regular
