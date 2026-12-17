import RitzPk.RadialV5Bound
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

def moment (e : H01 Ω) (z : V) :=
  ∫ x in (Ω : Set V), ‖x-z‖^2 * ‖H01_gradient Ω e x‖^2

theorem radial_weak (hΩ : Bornology.IsBounded (Ω : Set V)) {z : V} (hz : z ∈ Ω)
    {h μ : ℝ} (hm : 0 < μ) (hmh : μ ≤ h) (hb : h ≤ diam (closure (Ω : Set V)))
    (e : H01 Ω) :
    2*h*(∫ x in (Ω : Set V), ‖H01_gradient Ω e x‖) ≤
      h^2*‖H01_gradient Ω e‖^2 + moment e z + h^2*(diskCost Ω*(1+|Real.log μ|)) := by
  letI : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  have hh := hm.trans_le hmh
  have hi : IntegrableOn (fun x => ‖H01_gradient Ω e x‖) (Ω : Set V) volume :=
    ((Lp.memLp (H01_gradient Ω e)).restrict _).norm.integrable (by norm_num)
  have hi2 : IntegrableOn (fun x => ‖H01_gradient Ω e x‖^2) (Ω : Set V) volume :=
    (Lp.memLp (H01_gradient Ω e)).norm.integrable_sq.integrableOn
  have hw : IntegrableOn (fun x => ‖x-z‖^2 * ‖H01_gradient Ω e x‖^2) (Ω : Set V) volume := by
    apply Integrable.bdd_mul (c:=diam (Ω : Set V)^2) hi2 (by fun_prop)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hΩ hx hz) _
  have hq : IntegrableOn (fun x : V => (h^2+‖x-z‖^2)⁻¹) (Ω : Set V) volume :=
    ((show Continuous (fun x : V => (h^2+‖x-z‖^2)⁻¹) from by
      fun_prop (disch:=intro x; positivity)).continuousOn.integrableOn_compact
        hΩ.isCompact_closure).mono_set subset_closure
  have he : (∫ x in (Ω : Set V), ‖H01_gradient Ω e x‖^2) = ‖H01_gradient Ω e‖^2 := by
    rw [← H01_dirichlet_self_eq_norm_gradient_sq,H01_dirichlet_eq_setIntegral]
    simp only [real_inner_self_eq_norm_sq]
  have hres := integral_mono (hi.const_mul (2*h)) (((hi2.const_mul (h^2)).add hw).add
    (hq.const_mul (h^2))) (fun x => young_weight _ _ _ hh)
  rw [integral_add' ((hi2.const_mul (h^2)).add hw) (hq.const_mul (h^2)),
    integral_add' (hi2.const_mul (h^2)) hw] at hres
  simp only [integral_const_mul,he] at hres
  exact hres.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (radial_bound hΩ hz hm hmh hb) (sq_nonneg _)))

end RitzPk.PlanarV5
