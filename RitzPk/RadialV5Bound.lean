import RitzPk.RadialV5Disk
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

def diskCost (Ω : TopologicalSpace.Opens V) := volume.real (ball (0 : V) 1) * domainLog Ω

theorem radial_bound (hΩ : Bornology.IsBounded (Ω : Set V)) {z : V} (hz : z ∈ Ω)
    {h μ : ℝ} (hm : 0 < μ) (hmh : μ ≤ h) (hb : h ≤ diam (closure (Ω : Set V))) :
    (∫ x in (Ω : Set V), (h^2+‖x-z‖^2)⁻¹) ≤ diskCost Ω * (1+|Real.log μ|) := by
  let b := diam (closure (Ω : Set V))
  have hh := hm.trans_le hmh
  have hi : IntegrableOn (fun x : V => (h^2+‖x-z‖^2)⁻¹) (closedBall z b) volume :=
    (show Continuous (fun x : V => (h^2+‖x-z‖^2)⁻¹) from by
      fun_prop (disch:=intro x; positivity)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply (setIntegral_mono_set hi (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun _ hx => mem_closedBall.mpr
      (dist_le_diam_of_mem hΩ.closure (subset_closure hx) (subset_closure hz)))).trans
  rw [disk_integral _ hh diam_nonneg,diskCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  simpa only [domainLog,logScale,div_one] using
    log_bound one_pos hm hmh hb (show 0 ≤ b from diam_nonneg) le_rfl

theorem young_weight (h r t : ℝ) (hh : 0 < h) :
    2*h*t ≤ h^2*t^2 + r^2*t^2 + h^2*(h^2+r^2)⁻¹ := by
  have ha : 0 < h^2+r^2 := by positivity
  rw [← div_eq_mul_inv,← sub_le_iff_le_add',(le_div_iff₀ ha)]
  nlinarith only [sq_nonneg ((h^2+r^2)*t-h)]

end RitzPk.PlanarV5
