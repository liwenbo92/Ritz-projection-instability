import RitzPk.MomentV5Mixed
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import RitzPk.MomentV5Product
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {Ω : TopologicalSpace.Opens V}
open LocalEnergy Completion

open scoped Distributions ContDiff
open InnerProductSpace
variable (hΩ : Bornology.IsBounded (Ω : Set V))

include hΩ in
theorem square_weight (z : V) (e : H01 Ω) :
    ∃ v : H01 Ω, H01_value Ω v =ᵐ[volume] (fun x => ‖x-z‖^2 * H01_value Ω e x) ∧
      H01_gradient Ω v =ᵐ[volume] (fun x => ‖x-z‖^2 • H01_gradient Ω e x +
        H01_value Ω e x • ((2:ℝ) • (x-z))) ∧
      moment e z = 2*‖H01_value Ω e‖^2 + H01_dirichlet Ω e v := by
  have hf : ContDiff ℝ ∞ (fun x : V => ‖x-z‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hg : Continuous (fun x : V => (2:ℝ) • (x-z)) := by fun_prop
  have hd (x y : V) : fderiv ℝ (fun t => ‖t-z‖^2) x y =
      inner ℝ ((2:ℝ) • (x-z)) y := by
    have h := ((hasFDerivAt_id x).sub_const z).norm_sq
    simp only [id_eq,ContinuousLinearMap.comp_id] at h
    rw [h.fderiv,real_inner_smul_left]
    simp [inner_sub_left]
  obtain ⟨v,hv,hg'⟩ := multiply hΩ hf hg hd e
  refine ⟨v,hv,hg',?_⟩
  let w := vectorWeight hΩ z (H01_value Ω e)
  let u := H01_gradient Ω e
  have hm : moment e z = inner ℝ u (H01_gradient Ω v - (2:ℝ) • w) := by
    rw [L2.inner_def,moment,← integral_indicator Ω.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hg',Lp.coeFn_sub (H01_gradient Ω v) ((2:ℝ) • w),Lp.coeFn_smul (2:ℝ) w,
      weighted_ae hΩ z _ e.property,(H01_zero_outside Ω e.property).2] with x hv' hs hc hw hu
    change w x = H01_value Ω e x • (x-z) at hw
    change x ∉ (Ω : Set V) → u x = 0 at hu
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx,hs,Pi.sub_apply,hv',hc,Pi.smul_apply,hw,
        smul_comm (H01_value Ω e x) (2:ℝ),add_sub_cancel_right,
        real_inner_smul_right]
      exact congrArg (_ * ·) (real_inner_self_eq_norm_sq (u x)).symm
    rw [indicator_of_notMem hx,hu hx,inner_zero_left]
  rw [hm,inner_sub_right,real_inner_smul_right]
  have h : inner ℝ u w = -‖H01_value Ω e‖^2 := mixed hΩ z e
  rw [h]
  unfold H01_dirichlet u
  ring

end RitzPk.PlanarV5
