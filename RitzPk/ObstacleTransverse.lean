import RitzPk.ObstacleImplicit
import RitzPk.Completion.Geometry.MatchedOutwardComparison

/-! A quantitative frozen direction cannot be tangent to the explicit
regular level. Perturb that direction slightly inward and use the two
Lipschitz bounds to contradict the prescribed sign of the rough gauge. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open scoped NNReal
open Filter Metric RitzMain.Analysis.Sobolev RitzPk.Completion
open RitzPk.Completion.Geometry P18

variable (W : Family)
def Family.level (W : Family) := W.P.level (0:Fin 2) 1
theorem Family.smooth_level : ContDiff ℝ 1 W.level := W.P.level_smooth _ _
theorem Family.level_jet (z : E 2) : Jet W W.level z := by
  let R := ‖z‖+1
  refine ⟨W.smooth_level.contDiffAt,4+30*R^4,by positivity,ball z 1,ball_mem_nhds _ zero_lt_one,?_⟩
  intro x hx y hy m
  have aux (a : E 2) (h : a ∈ ball z 1) : ‖a‖ ≤ R := by
    unfold R
    rw [mem_ball,dist_eq_norm] at h
    linarith [norm_le_norm_sub_add a z]
  have hm := W.P.gradient_modulus 0 1 (aux _ hx) (aux _ hy)
  simp only [gradient,←map_sub,LinearIsometryEquiv.norm_map] at hm
  apply hm.trans
  rw [add_mul]
  apply add_le_add
  · apply (W.diff m _ _).trans
    unfold Family.rho
    linarith [mul_le_mul_of_nonneg_left (coord_dist x y 0) (W.lam_pos m).le,
      mul_nonneg (W.lam_pos m).le (dist_nonneg (x:=x) (y:=y))]
  · exact mul_le_mul_of_nonneg_left (W.rho_dom m dist_nonneg) (by positivity)

variable {A : RoughGauge (W.P.domain (0:Fin 2) 1)} (B : GaugeLevel A) {x : E 2}

theorem transverse (hx : x ∈ B.active) :
    deriv (fun t => W.level (A.ray x t)) (B.hit x) ≠ 0 := by
  let z := A.ray x (B.hit x)
  obtain ⟨ht,he⟩ := B.hit_spec hx
  have hz : z ∈ frontier (W.P.domain (0:Fin 2) 1 : Set (E 2)) := (A.edge z).mpr he
  let n := W.P.normal (0:Fin 2) 1
  have hn : IsOutwardNormal _ z (n z) := (W.P.normal_spec (show (0:Fin 2) ≠ 1 by decide)).1 z hz
  have hd : HasDerivAt (A.ray x) (A.V x) (B.hit x) := by
    simpa only [RoughGauge.ray,one_smul] using!
      ((hasDerivAt_id' (B.hit x)).smul_const (A.V x)).const_add x
  have hf := (W.smooth_level.differentiable one_ne_zero z).hasFDerivAt
  have hder : HasDerivAt (fun t => W.level (A.ray x t)) (fderiv ℝ W.level z (A.V x))
      (B.hit x) := hf.comp_hasDerivAt _ hd
  intro hzero
  rw [hder.deriv,←inner_gradient_left] at hzero
  have horth : inner ℝ (n z) (A.V x) = 0 := by
    change inner ℝ (‖gradient W.level z‖⁻¹ • gradient W.level z) _ = _
    rw [real_inner_smul_left,hzero,mul_zero]
  let v := A.V x - (A.c/4) • n z
  have hneg : inner ℝ (n z) v < 0 := by
    unfold v
    rw [inner_sub_right,horth,inner_smul_right,
      real_inner_self_eq_norm_sq,hn.1]
    linarith [A.c_pos]
  have hin := Completion.Geometry.Matched.outwardNormal_eventually_ray_inside hn hneg
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |B.hit x + t| < B.T :=
    (continuous_const.add continuous_id).abs.continuousAt.continuousWithinAt.eventually
      (Iio_mem_nhds (by simpa using ht))
  obtain ⟨t,hin',hs,ht'⟩ := (hin.and (hsmall.and
    (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin))).exists
  have hh := B.rise_f (B.active_near hx)
    (show |B.hit x| ≤ 2*B.T by linarith [B.time_pos])
    (show |B.hit x+t| ≤ 2*B.T by linarith [B.time_pos]) (le_add_of_nonneg_right ht'.le)
  rw [he,sub_zero,add_sub_cancel_left] at hh
  have hl := A.lip.dist_le_mul (A.ray x (B.hit x+t)) (z+t • v)
  have hid : A.ray x (B.hit x+t) - (z+t • v) = t • ((A.c/4) • n z) := by
    unfold z v RoughGauge.ray
    rw [add_smul,smul_sub]
    abel
  rw [Real.dist_eq,dist_eq_norm,hid,norm_smul,norm_smul,hn.1,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht',abs_of_pos (div_pos A.c_pos (by norm_num)),
    NNReal.coe_ofNat] at hl
  linarith [abs_le.mp hl,(A.inside _).mp hin', mul_pos ht' A.c_pos]

end RitzPk.Obstacle.Sparse
