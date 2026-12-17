import V09Audit.Implicit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open Completion Completion.Public Completion.Geometry Completion.Geometry.P18.GaugeLevel Completion.Public.FixedFlowHeight
open scoped NNReal Topology Classical
variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {α : Gauge}

/-- Recenter inside one of the original charts. The modulus does not change. -/
theorem recenter (hq : 1 ≤ q) {x z : E d} (G : BoundaryGraph (Ω : Set (E d)) z)
    (hG : ContDiffOn ℝ q G.height (ball 0 G.radius)) (hx : x ∈ ball z G.radius)
    (hf : x ∈ frontier (Ω : Set (E d)))
    (ht : Jet q α G.height (tangentPart G.axis (x-z))) :
    ∃ H : BoundaryGraph (Ω : Set (E d)) x,
      ContDiffOn ℝ q H.height (ball 0 H.radius) ∧ Jet q α H.height 0 := by
  let a := tangentPart G.axis (x-z)
  let b := G.height a
  let r := G.radius - dist x z
  have hr : 0 < r := sub_pos.mpr (mem_ball.mp hx)
  have ha : ‖a‖ ≤ dist x z := by
    rw [dist_eq_norm]
    exact norm_tangentPart_le G.axis_unit _
  have he : inner ℝ G.axis (x-z) = b :=
    sub_eq_zero.mp (boundaryResidual_zero G (hG.of_le (by exact_mod_cast hq)) hx hf)
  let u := fun y : E d => y+a
  let v := fun t : ℝ => t-b
  have hu : ContDiff ℝ (↑(q+1 : ℕ)) u := contDiff_id.add contDiff_const
  have hv : ContDiff ℝ (↑(q+1 : ℕ)) v := contDiff_id.sub contDiff_const
  have hj : Jet q α G.height (u 0) := by simpa only [u,zero_add] using ht
  have hk : Jet q α (v ∘ G.height ∘ u) 0 := (hj.pre hu.contDiffAt).post hv.contDiffAt
  have hm : MapsTo u (ball 0 r) (ball 0 G.radius) := by
    intro y hy
    simp only [mem_ball,dist_zero_right,r] at hy
    rw [mem_ball,dist_zero_right]
    exact (norm_add_le y a).trans_lt (by linarith)
  have hs : ContDiffOn ℝ q (v ∘ G.height ∘ u) (ball 0 r) :=
    (hv.of_le (by exact_mod_cast Nat.le_succ q)).comp_contDiffOn
      (hG.comp ((hu.of_le (by exact_mod_cast Nat.le_succ q)).contDiffOn) hm)
  refine ⟨⟨r,hr,G.axis,G.axis_unit,v ∘ G.height ∘ u,by simp [u,v,b],
    hk.1.continuousAt,?_⟩,hs,hk⟩
  intro y hy
  have hyz : y ∈ ball z G.radius := by
    rw [mem_ball] at hy ⊢
    unfold r at hy
    linarith [dist_triangle y x z]
  have ht' : tangentPart G.axis (y-z) = u (tangentPart G.axis (y-x)) := by
    unfold u a tangentPart
    rw [show y-z = y-x+(x-z) by abel, inner_add_right,add_smul]
    abel
  rw [G.mem_iff _ hyz,ht',show y-z = y-x+(x-z) by abel,inner_add_right,he]
  exact (lt_sub_iff_add_lt).symm

structure Atlas (Ω : TopologicalSpace.Opens (E d)) (q : ℕ) where
  s : Finset (frontier (Ω : Set (E d)))
  chart : ∀ i : ↥s, BoundaryGraph (Ω : Set (E d)) i.val.val
  regular : ∀ i, ContDiffOn ℝ q (chart i).height (ball 0 (chart i).radius)
  cover : frontier (Ω : Set (E d)) ⊆ ⋃ i, ball i.val.val ((chart i).radius/2)

theorem atlas_exists (hb : Bornology.IsBounded (Ω : Set (E d)))
    (h : HasOneSidedRegularBoundary (Ω : Set (E d)) q) : Nonempty (Atlas Ω q) := by
  let S := frontier (Ω : Set (E d))
  choose G hg using fun i : S => h i.val i.property
  let U := fun i : S => ball i.val ((G i).radius/2)
  have hc : IsCompact S := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have cov : S ⊆ ⋃ i, U i := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (G ⟨z,hz⟩).radius_pos)⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) cov
  refine ⟨s,fun i => G i.val,fun i => hg i.val,?_⟩
  intro z hz
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (hs hz)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hz'⟩

variable (P : Atlas Ω q)
def Atlas.patch (i : ↥P.s) := closedBall (0 : E d) ((P.chart i).radius/2)
def Atlas.top (i : ↥P.s) := iteratedFDeriv ℝ q (P.chart i).height
def Atlas.values (t : ℝ) : Set ℝ := {v | ∃ i, ∃ x ∈ P.patch i, ∃ y ∈ P.patch i,
  dist x y ≤ t ∧ v = ‖P.top i x - P.top i y‖}

theorem Atlas.bounded (t : ℝ) : BddAbove (P.values t) := by
  have hb (i : ↥P.s) : ∃ C, ∀ x ∈ P.patch i, ‖P.top i x‖ ≤ C := by
    apply (isCompact_closedBall _ _).exists_bound_of_continuousOn
    intro x hx
    exact ((P.regular i).contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (half_lt_self (P.chart i).radius_pos) hx))).continuousAt_iteratedFDeriv
      (k := q) le_rfl |>.continuousWithinAt
  choose C hC using hb
  have hc (i : ↥P.s) : 0 ≤ C i := (norm_nonneg _).trans
    (hC i _ (mem_closedBall_self (half_pos (P.chart i).radius_pos).le))
  have hl (i : ↥P.s) : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (f := C) (fun j _ => hc j) (Finset.mem_univ i)
  refine ⟨(∑ j, C j)+(∑ j, C j),?_⟩
  rintro v ⟨i,x,hx,y,hy,_,rfl⟩
  exact (norm_sub_le _ _).trans
    (add_le_add ((hC i _ hx).trans (hl i)) ((hC i _ hy).trans (hl i)))

def Atlas.gauge : Gauge where
  ω t := t + sSup (P.values t)
  mono := by
    intro a _ b _ hab
    refine add_le_add hab (Real.sSup_le ?_ (Real.sSup_nonneg ?_))
    · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
      exact le_csSup (P.bounded b) ⟨i,x,hx,y,hy,hxy.trans hab,rfl⟩
    · rintro v ⟨i,x,hx,y,hy,_,rfl⟩
      exact norm_nonneg _
  lower := by
    intro t _
    apply le_add_of_nonneg_right
    apply Real.sSup_nonneg
    rintro v ⟨i,x,hx,y,hy,_,rfl⟩
    exact norm_nonneg _

theorem Atlas.bound (hq : 1 ≤ q) : AtlasBound Ω q P.gauge := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (P.cover hx)
  let G := P.chart i
  have hlt := half_lt_self G.radius_pos
  apply recenter hq G (P.regular i) (ball_subset_ball hlt.le hi) hx
  let a := tangentPart G.axis (x-i.val.val)
  have ha : a ∈ ball 0 (G.radius/2) := by
    rw [mem_ball,dist_zero_right]
    apply (norm_tangentPart_le G.axis_unit _).trans_lt
    rwa [mem_ball,dist_eq_norm] at hi
  refine ⟨(P.regular i).contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hlt.le ha)),
    1,1,zero_le_one,zero_le_one,P.patch i,
    mem_of_superset (isOpen_ball.mem_nhds ha) ball_subset_closedBall,?_⟩
  intro y hy z hz
  rw [one_mul,one_mul]
  exact (le_csSup (P.bounded (dist y z)) ⟨i,y,hy,z,hz,le_rfl,rfl⟩).trans
    (le_add_of_nonneg_left dist_nonneg)

end RitzPk.V09Audit
end
