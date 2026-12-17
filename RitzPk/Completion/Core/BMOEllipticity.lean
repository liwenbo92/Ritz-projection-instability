import RitzPk.Completion.Core.ExactBMOOscAffine
import RitzPk.Completion.Geometry.HostMetricComparison

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.BMO
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric Geometry.Host AffineOsc
open scoped Topology
variable {d : ℕ} {l u : ℝ}

theorem det_bounds (A : E d ≃L[ℝ] E d) (hl : 0 < l) (hu : 0 < u)
    (hA : ‖A.toContinuousLinearMap‖ ≤ u) (hI : ‖A.symm.toContinuousLinearMap‖ ≤ l⁻¹) :
    l^d ≤ |A.toContinuousLinearMap.det| ∧ |A.toContinuousLinearMap.det| ≤ u^d := by
  let e := A.toLinearEquiv.toAffineEquiv
  let U := ball (0 : E d) (1:ℝ)
  have hU : MeasurableSet U := measurableSet_ball
  have hm : 0 < volume.real U := ball_mass_pos _ zero_lt_one
  have hin : ball (0 : E d) (l*1) ⊆ e '' U := by
    intro y hy
    rw [mem_ball,dist_zero_right] at hy
    refine ⟨A.symm y,?_,A.apply_symm_apply y⟩
    change A.symm y ∈ ball (0 : E d) 1
    rw [mem_ball,dist_zero_right]
    calc
      _ ≤ l⁻¹ * ‖y‖ := (A.symm.toContinuousLinearMap.le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hI (norm_nonneg _))
      _ < 1 := by rw [← div_eq_inv_mul,div_lt_iff₀ hl,mul_comm (1 : ℝ) l]; exact hy
  have hout : e '' U ⊆ ball (0 : E d) (u*1) := by
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ ball (0 : E d) 1 at hx
    rw [mem_ball,dist_zero_right] at hx ⊢
    exact lt_of_le_of_lt ((A.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (mul_lt_mul_of_pos_left hx hu)
  have hi : IntegrableOn (fun _ : E d => (1 : ℝ)) (e '' U) volume :=
    (integrable_image_iff e hU _).mpr (integrableOn_const isBounded_ball.measure_lt_top.ne)
  have hlower : (∫ _x in ball (0 : E d) (l*1), (1:ℝ)) ≤ ∫ _x in e '' U, (1:ℝ) :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => zero_le_one)
      (Filter.Eventually.of_forall fun _ hx => hin hx)
  have hupper : (∫ _x in e '' U, (1:ℝ)) ≤ ∫ _x in ball (0 : E d) (u*1), (1:ℝ) :=
    setIntegral_mono_set (integrableOn_const isBounded_ball.measure_lt_top.ne)
      (Filter.Eventually.of_forall fun _ => zero_le_one)
      (Filter.Eventually.of_forall fun _ hx => hout hx)
  rw [integral_image e hU (fun _ => (1:ℝ))] at hlower hupper
  have hd : jac e = |A.toContinuousLinearMap.det| := rfl
  have hvol (r : ℝ) (hr : 0 < r) :
      volume.real (ball (0 : E d) (r*1)) = r^d * volume.real U :=
    ball_mass_scale _ _ hr
  simp only [setIntegral_const,smul_eq_mul,hd,hvol l hl,hvol u hu] at hlower hupper
  exact ⟨le_of_mul_le_mul_right (by simpa only [mul_one] using hlower) hm,
    le_of_mul_le_mul_right (by simpa only [mul_one] using hupper) hm⟩

end RitzPk.Completion.BMO
