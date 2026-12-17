import RitzPk.FlowV9Derivative
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

open Completion Completion.Geometry
variable (B : GaugeLevel A)

def decode (x : E d) : E d × ℝ :=
  if h : ∃ y : E d × ℝ, |y.2| ≤ B.T ∧ cylinder B y = (x,0) then h.choose else 0

theorem decode_eq {y : E d × ℝ} {x : E d} (ht : |y.2| ≤ B.T)
    (he : cylinder B y = (x,0)) : decode B x = y := by
  have h : ∃ w : E d × ℝ, |w.2| ≤ B.T ∧ cylinder B w = (x,0) := ⟨y,ht,he⟩
  have hp : B.g y.1 = 0 := congrArg Prod.snd he
  have hl : dist y h.choose ≤ (tubeCost A * 2) * dist (cylinder B y) (cylinder B h.choose) :=
    based B hp _ ht h.choose_spec.1
  rw [he,h.choose_spec.2,dist_self,mul_zero] at hl
  rw [decode,dif_pos h]
  exact (dist_le_zero.mp hl).symm

theorem decode_smooth {p : E d} (hp : B.g p = 0) {s : ℝ} (hs : |s| < B.T) :
    ContDiffAt ℝ ∞ (decode B) (A.ray p s) := by
  obtain ⟨D,hd⟩ := nonsingular B hp hs
  have hf := (cyl_smooth B).contDiffAt (x := (p,s))
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let F := hf.toOpenPartialHomeomorph (cylinder B) hd h0
  let u := fun x : E d => (x,(0:ℝ))
  have hu : ContDiff ℝ ∞ u := contDiff_id.prodMk contDiff_const
  have he : u (A.ray p s) = cylinder B (p,s) := Prod.ext rfl hp.symm
  have hg : ContDiffAt ℝ ∞ F.symm (u (A.ray p s)) := by
    rw [he]; exact hf.to_localInverse hd h0
  have hmem : u (A.ray p s) ∈ F.target := by
    rw [he]; exact hf.image_mem_toOpenPartialHomeomorph_target hd h0
  have hct := hg.comp (A.ray p s) hu.contDiffAt
  apply hct.congr_of_eventuallyEq
  have ht : |(F.symm (u (A.ray p s))).2| < B.T := by
    rw [he]; change |(F.symm (F (p,s))).2| < B.T
    rw [F.left_inv (hf.mem_toOpenPartialHomeomorph_source hd h0)]
    exact hs
  filter_upwards [hu.continuous.continuousAt (F.open_target.mem_nhds hmem),
    hct.continuousAt.snd.abs.eventually (gt_mem_nhds ht)] with x hx hx'
  exact decode_eq B hx'.le (F.right_inv hx)

variable [NeZero d]
theorem on_boundary (X : Base Ω) {x : E d} (hx : x ∈ frontier (Ω : Set (E d))) :
    ContDiffAt ℝ ∞ (decode X.B) x ∧ X.B.g (decode X.B x).1 = 0 ∧
    (decode X.B x).2 = X.b (decode X.B x).1 ∧ (decode X.B x).1 = (actual X).home.symm x ∧
    X.A.ray (decode X.B x).1 (decode X.B x).2 = x := by
  rw [← actual_image X,(actual X).graph] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  have ht := ((actual X).small p hp).1
  have hlt : |(actual X).z p| < X.B.T := ht.trans_lt (half_lt_self X.B.time_pos)
  dsimp only
  rw [decode_eq X.B (x := X.A.ray p ((actual X).z p)) (y := (p,(actual X).z p)) hlt.le (Prod.ext rfl hp)]
  refine ⟨decode_smooth X.B hp hlt,hp,rfl,?_,rfl⟩
  rw [← (actual X).at_zero hp,Homeomorph.symm_apply_apply]
end RitzPk.FitV9.Tube
end
