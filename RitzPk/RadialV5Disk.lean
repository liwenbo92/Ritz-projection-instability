import RitzPk.GreenV5Rate
import Mathlib.MeasureTheory.Constructions.HaarToSphere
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

theorem radial_primitive {h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b) :
    (∫ t in Ioc (0:ℝ) b, t * (h^2 + t^2)⁻¹) =
      (Real.log (h^2 + b^2) - Real.log (h^2))/2 := by
  have hd (t : ℝ) : HasDerivAt (fun x => Real.log (h^2+x^2)/2) (t*(h^2+t^2)⁻¹) t := by
    convert (((hasDerivAt_id' t).pow 2).const_add (h^2) |>.log
      (by change h^2+t^2 ≠ 0; positivity)).div_const 2 using 1
    all_goals first | rfl | (simp only [Pi.pow_apply]; ring)
  rw [← intervalIntegral.integral_of_le hb,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (Continuous.intervalIntegrable (by fun_prop (disch:=intro x; positivity)) _ _)]
  simp
  ring

theorem disk_integral (z : V) {h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b) :
    (∫ x in closedBall z b, (h^2+‖x-z‖^2)⁻¹) =
      volume.real (ball (0 : V) 1) * (Real.log (h^2+b^2)-Real.log (h^2)) := by
  let f := (Iic b).indicator (fun t : ℝ => (h^2+t^2)⁻¹)
  have h1 : (closedBall z b).indicator (fun x => (h^2+‖x-z‖^2)⁻¹) =
      fun x => f ‖x-z‖ := by
    ext x
    simp [Set.indicator,f,mem_closedBall,dist_eq_norm]
  rw [← integral_indicator measurableSet_closedBall,h1,
    integral_sub_right_eq_self (fun x : V => f ‖x‖) z,integral_fun_norm_addHaar]
  have h2 : (fun t : ℝ => t ^ (Module.finrank ℝ V - 1) • f t) =
      (Iic b).indicator (fun t => t * (h^2+t^2)⁻¹) := by
    ext t
    simp [E,f,Set.indicator]
  rw [h2,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm,Ioi_inter_Iic,radial_primitive hh hb]
  simp [E,smul_eq_mul]
  ring

end RitzPk.PlanarV5
