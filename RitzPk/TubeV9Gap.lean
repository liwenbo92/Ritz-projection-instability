import RitzPk.TubeV9Small
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

variable (B : GaugeLevel A) [NeZero d]

def band := {x | ∃ p, B.g p = 0 ∧ ∃ t, |t| ≤ B.T ∧ x = A.ray p t}

theorem pull_error {p : E d} {s t : ℝ} (hs : |s| ≤ B.T) (ht : |t| ≤ B.T) :
    dist (A.ray p (s-t)) ((B.ambient t ht).symm (A.ray p s)) ≤ A.c/8*|s-t| := by
  let q := (B.ambient t ht).symm (A.ray p s)
  have he : A.ray p (s-t) + t • A.V p = A.ray p s := by
    rw [A.ray_step p (s-t) s,show s-(s-t)=t by ring]
  have hq : A.ray q t = A.ray p s := B.ray_inverse _ _ _
  have h1 : dist p q ≤ 2*A.L*|s-t| := by
    have h := B.inverse_time hs ht (A.ray p s)
    rw [← B.ambient_apply s hs,Homeomorph.symm_apply_apply,Real.dist_eq,B.ambient_apply] at h
    exact h
  change dist _ q ≤ _
  rw [← dist_add_right (A.ray p (s-t)) q (t • A.V p),he,← hq,RoughGauge.ray,dist_add_left,dist_comm]
  exact (B.shift_error ht p q).trans
    ((mul_le_mul_of_nonneg_left h1 (mul_nonneg B.time_pos.le A.L_pos.le)).trans (by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      linarith only [B.inverse_budget]))

theorem endpoint {p : E d} (hp : B.g p = 0) {s t : ℝ} (hs : |s| ≤ B.T) (ht : |t| ≤ B.T) :
    let g := B.g ((B.ambient t ht).symm (A.ray p s))
    (t ≤ s → A.c/2*(s-t) ≤ g) ∧ (s ≤ t → g ≤ A.c/2*(s-t)) := by
  intro g
  have he := pull_error B (p := p) hs ht
  have hv : |s-t| ≤ 2*B.T := by linarith [abs_sub s t]
  have h0 : |(0:ℝ)| ≤ 2*B.T := by rw [abs_zero]; linarith [B.time_pos]
  constructor
  · intro h
    have hh := B.rise_g (B.near_zero hp) h0 hv (sub_nonneg.mpr h)
    rw [A.ray_zero,hp,sub_zero,sub_zero] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
    unfold g
    linarith only [hh,he,B.lip (A.ray p (s-t)) ((B.ambient t ht).symm (A.ray p s)),
      mul_nonneg A.c_pos.le (sub_nonneg.mpr h)]
  · intro h
    have hh := B.rise_g (B.near_zero hp) hv h0 (sub_nonpos.mpr h)
    rw [A.ray_zero,hp] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr h),dist_comm] at he
    unfold g
    linarith only [hh,he,B.lip ((B.ambient t ht).symm (A.ray p s)) (A.ray p (s-t)),
      mul_nonneg A.c_pos.le (sub_nonneg.mpr h)]

theorem gap {p : E d} (hp : B.g p = 0) {s : ℝ} (hs : |s| ≤ 3*B.T/4)
    {x : E d} (hx : x ∉ band B) :
    A.c*B.T/32 ≤ dist (A.ray p s) x := by
  have ht : |s| ≤ B.T := hs.trans (by linarith [B.time_pos])
  have h (t) (h : |t| ≤ B.T) := (B.inverse_lip t h).dist_le_mul (A.ray p s) x
  simp only [NNReal.coe_ofNat] at h
  by_contra! hn
  have hl : 0 ≤ B.g ((B.ambient (-B.T) B.abs_left).symm x) := by
    have hu := (endpoint B hp ht B.abs_left).1 (abs_le.mp ht).1
    have hh := B.lip ((B.ambient (-B.T) B.abs_left).symm (A.ray p s)) ((B.ambient (-B.T) B.abs_left).symm x)
    linarith only [hu,hh,h _ B.abs_left,hn,
      mul_le_mul_of_nonneg_left (abs_le.mp hs).1 A.c_pos.le]
  have hr : B.g ((B.ambient B.T B.abs_right).symm x) ≤ 0 := by
    have hu := (endpoint B hp ht B.abs_right).2 (abs_le.mp ht).2
    have hh := B.lip ((B.ambient B.T B.abs_right).symm x) ((B.ambient B.T B.abs_right).symm (A.ray p s))
    rw [dist_comm] at hh
    linarith only [hu,hh,h _ B.abs_right,hn,
      mul_le_mul_of_nonneg_left (abs_le.mp hs).2 A.c_pos.le]
  obtain ⟨y,t,ht',hy,he⟩ := B.cross B.abs_left B.abs_right (neg_le_self B.time_pos.le) x hl hr
  exact hx ⟨y,hy,t,abs_le.mpr ht',he⟩

end RitzPk.FitV9.Tube
end
