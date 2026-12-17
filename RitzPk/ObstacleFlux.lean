import RitzPk.ObstacleRadial

/-! Bounding the integral of a directional derivative by the oscillation
of its primitive and a chord of a compact convex body. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Inverse
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {d k : ℕ}

variable {K : Set (E d)} {f u q : E d → ℝ}

theorem chord_flux (hK : IsCompact K) (hc : Convex ℝ K) (hf : ContDiff ℝ 1 f)
    {M : ℝ} (h : ∀ x ∈ K, |f x| ≤ M) {z w : E d} (hz : z ∈ K) (hw : w ∈ K) :
    (∫ x in K, fderiv ℝ f x (z-w)) ≤ 2*d*volume.real K*M := by
  have h1 := radial_nonneg hK hc (hf.add (contDiff_const (c:=M)))
    (fun x hx => by linarith [abs_le.mp (h x hx)]) hz
  have h2 := radial_nonneg hK hc ((contDiff_const (c:=M)).sub hf)
    (fun x hx => by linarith [abs_le.mp (h x hx)]) hw
  have hi := hf.continuous.continuousOn.integrableOn_compact (μ:=volume) hK
  have hm : IntegrableOn (fun _ => M) K volume := continuousOn_const.integrableOn_compact hK
  have hd (y : E d) : IntegrableOn (fun x => fderiv ℝ f x (y-x)) K volume :=
    ((hf.continuous_fderiv (by simp)).clm_apply
      (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact hK
  simp only [fderiv_add_const,fderiv_const_sub,neg_apply,
    integral_neg,integral_add hi hm,integral_sub hm hi,setIntegral_const,smul_eq_mul] at h1 h2
  have he : (∫ x in K, fderiv ℝ f x (z-w)) =
      (∫ x in K, fderiv ℝ f x (z-x)) - (∫ x in K, fderiv ℝ f x (w-x)) := by
    rw [← integral_sub (hd z) (hd w)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [map_sub]
  rw [he]
  linarith

theorem source_flux (hK : IsCompact K) (hc : Convex ℝ K)
    (hu : ContDiff ℝ 1 u) (hq : ContDiff ℝ 1 q)
    {U Q r ρ : ℝ} (hU : 0 ≤ U) (hr : 0 < r) (hρ : 0 < ρ)
    (hu' : ∀ x ∈ K, |u x| ≤ U) (hq' : ∀ x ∈ K, |q x| ≤ Q)
    (hq'' : ∀ x ∈ K, r * ‖fderiv ℝ q x‖ ≤ Q)
    {z : E d} (hb : closedBall z (r*ρ) ⊆ K) {v : E d} (hv : ‖v‖ ≤ 1) :
    r * (∫ x in K, fderiv ℝ u x v * q x) ≤ (2*d/ρ+1)*volume.real K*U*Q := by
  have hp := mul_pos hr hρ
  have hz := hb (mem_closedBall_self hp.le)
  have hz' : z+(r*ρ) • v ∈ K := by
    apply hb
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le hv
  have hh := chord_flux hK hc (hu.mul hq) (M:=U*Q) (fun x hx => by
    rw [abs_mul]
    exact mul_le_mul (hu' x hx) (hq' x hx) (abs_nonneg _) hU) hz' hz
  have hg : ∀ x, fderiv ℝ (fun y => u y*q y) x (z+(r*ρ) • v-z) =
      (r*ρ) * (fderiv ℝ u x v * q x + u x * fderiv ℝ q x v) := by
    intro x
    rw [add_sub_cancel_left, map_smul,smul_eq_mul,fderiv_fun_mul (hu.differentiable (by simp) _)
      (hq.differentiable (by simp) _)]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have hi : IntegrableOn (fun x => fderiv ℝ u x v * q x) K volume :=
    (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).mul hq.continuous).continuousOn.integrableOn_compact hK
  have hj : IntegrableOn (fun x => u x * fderiv ℝ q x v) K volume :=
    (hu.continuous.mul ((hq.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousOn.integrableOn_compact hK
  simp only [hg, integral_const_mul,integral_add hi hj] at hh
  have hj' : -volume.real K * (U*Q) ≤ r * ∫ x in K, u x * fderiv ℝ q x v := by
    rw [←integral_const_mul,neg_mul,←mul_neg,←smul_eq_mul,←setIntegral_const]
    apply integral_mono_ae (continuousOn_const.integrableOn_compact hK) (hj.const_mul r)
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    apply neg_le.mp
    apply (neg_le_abs _).trans
    have he := (fderiv ℝ q x).le_opNorm v
    rw [Real.norm_eq_abs] at he
    have hf := (mul_le_mul_of_nonneg_left (he.trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)) hr.le).trans (hq'' x hx)
    rw [abs_mul,abs_of_pos hr,abs_mul,mul_left_comm]
    exact mul_le_mul (hu' x hx) hf (by positivity) hU
  apply le_of_mul_le_mul_left _ hρ
  rw [←mul_assoc ρ ( _ * U),←mul_assoc ρ (_ * volume.real K),←mul_assoc ρ (2*(d:ℝ)/ρ+1),show ρ*(2*(d:ℝ)/ρ+1) = 2*d+ρ by field_simp]
  linarith [mul_le_mul_of_nonneg_left hj' hρ.le]

end RitzPk.Obstacle.Inverse
