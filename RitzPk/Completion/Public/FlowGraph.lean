import RitzPk.Completion.Public.FlowMotion

/-!
# The occupied side and the exact frontier of a shortened flow strip

Allow a nonconstant shift and use no differentiability of either height.
The closed lower strip is also the set on which the outer mesh is needed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : FixedFlowHeight Ω}
  {u : E d → ℝ} {L : ℝ≥0}

structure ShortHeight (P : FixedFlowHeight Ω) (u : E d → ℝ) (L : ℝ≥0) : Prop where
  lip : LipschitzOnWith L u (frontier (P.proxy : Set (E d)))
  gap : ∀ p ∈ frontier (P.proxy : Set (E d)),
    0 ≤ P.height p - u p ∧ P.height p - u p ≤ P.lower/2

def cap (P : FixedFlowHeight Ω) (u : E d → ℝ) (p : E d) := P.flow (p,u p)

def closedStrip (P : FixedFlowHeight Ω) (u : E d → ℝ) : Set (E d) :=
  P.flow '' {x | x.1 ∈ frontier (P.proxy : Set (E d)) ∧ 0 ≤ x.2 ∧ x.2 ≤ u x.1}

namespace ShortHeight
variable (H : ShortHeight P u L)
include H

theorem range (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    P.lower/2 ≤ u p ∧ u p ≤ P.upper := by
  obtain ⟨h₁,h₂⟩ := H.gap p hp
  obtain ⟨h₃,h₄⟩ := P.heightRange p hp
  constructor <;> linarith

theorem pos (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) : 0 < u p :=
  (half_pos P.lower_pos).trans_le (H.range p hp).1

theorem tube (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    (p,u p) ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0:ℝ) P.upper :=
  ⟨hp,(H.pos p hp).le,(H.range p hp).2⟩

theorem isOpen (hd : 0 < d) : IsOpen (P.subgraph u) := by
  obtain ⟨_,_,hm⟩ := P.vertical_ambient hd L
  obtain ⟨W,hw,_⟩ := hm u (P.lower/2) (half_pos P.lower_pos).le le_rfl H.lip H.gap
  rw [← hw]
  exact W.isOpenMap _ Ω.isOpen

theorem core_subset : closure (P.proxy : Set (E d)) ⊆ P.subgraph u := by
  rw [closure_eq_self_union_frontier, P.strip_eq u H.pos]
  rintro p (hp | hp)
  · exact Or.inl hp
  · exact Or.inr ⟨(p,0),⟨hp,le_rfl,H.pos p hp⟩,P.initial p hp⟩

theorem strip_compact : IsCompact (P.closedStrip u) := by
  obtain ⟨f,hf,he⟩ := H.lip.extend_real
  let S := frontier (P.proxy : Set (E d)) ×ˢ Icc (0 : ℝ) P.upper
  have hS : IsCompact S :=
    (P.proxyBounded.isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure).prod isCompact_Icc
  have hE : {x : E d × ℝ | x.1 ∈ frontier (P.proxy : Set (E d)) ∧
      0 ≤ x.2 ∧ x.2 ≤ u x.1} = S ∩ {x | x.2 ≤ f x.1} := by
    ext x
    constructor
    · rintro ⟨hp,ht,hu⟩
      exact ⟨⟨hp,ht,hu.trans (H.range _ hp).2⟩,hu.trans_eq (he hp)⟩
    · rintro ⟨⟨hp,ht,_⟩,hu⟩
      exact ⟨hp,ht,le_trans hu (he hp).symm.le⟩
  unfold closedStrip
  rw [hE]
  apply (hS.inter_right (isClosed_le continuous_snd (hf.continuous.comp continuous_fst))).image_of_continuousOn
  exact P.smooth.continuousOn.mono (fun _ hx =>
    P.smoothNeighborhood_contains (P.strip_subset_tube hx.1))

theorem cap_mem_closure (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    P.cap u p ∈ closure (P.subgraph u) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let B := P.metricConstant
  have hB : 0 < B := P.metricConstant_pos
  let a := min (u p) (ε/(2*B))
  have ha : 0 < a := lt_min (H.pos p hp) (by positivity)
  have ha' : B*a < ε := by
    have h := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
      (show a ≤ ε/(2*B) from min_le_right _ _)
    linarith
  let t := u p - a
  have ht : 0 ≤ t := sub_nonneg.mpr (min_le_left _ _)
  have htu : t < u p := sub_lt_self _ ha
  refine ⟨P.flow (p,t),?_,?_⟩
  · rw [P.strip_eq u H.pos]
    exact Or.inr ⟨(p,t),⟨hp,ht,htu⟩,rfl⟩
  · have h := (P.metric _ (P.strip_subset_tube (H.tube p hp)) (p,t)
      (P.strip_subset_tube ⟨hp,ht,htu.le.trans (H.range p hp).2⟩)).2
    have he : dist (p,u p) (p,t) = a := by
      rw [Prod.dist_eq]
      change max (dist p p) (dist (u p) t) = a
      rw [dist_self,Real.dist_eq,show u p-t = a by unfold t; ring,abs_of_pos ha,max_eq_right ha.le]
    rw [he] at h
    exact h.trans_lt ha'

theorem closure_eq : closure (P.subgraph u) =
    closure (P.proxy : Set (E d)) ∪ P.closedStrip u := by
  apply le_antisymm
  · apply closure_minimal _ (isClosed_closure.union H.strip_compact.isClosed)
    rw [P.strip_eq u H.pos]
    rintro x (hx | ⟨w,⟨hp,ht,hu⟩,rfl⟩)
    · exact Or.inl (subset_closure hx)
    · exact Or.inr ⟨w,⟨hp,ht,hu.le⟩,rfl⟩
  · refine union_subset (H.core_subset.trans subset_closure) ?_
    rintro x ⟨⟨p,t⟩,⟨hp,ht,hu⟩,rfl⟩
    change t ≤ u p at hu
    rcases hu.eq_or_lt with he | hl
    · subst t
      exact H.cap_mem_closure p hp
    · apply subset_closure
      rw [P.strip_eq u H.pos]
      exact Or.inr ⟨(p,t),⟨hp,ht,hl⟩,rfl⟩

/-- Travel a little past the graph. The clearance estimate at the
endpoint rules out the core even when the new time exceeds upper. -/
theorem outside (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d)))
    (t : ℝ) (ht : u p ≤ t) (hR : t ≤ P.R)
    (hnear : P.metricConstant * dist (P.cap u p) (P.flow (p,t)) < u p) :
    P.flow (p,t) ∉ P.subgraph u := by
  rw [P.strip_eq u H.pos]
  rintro (hc | ⟨w,⟨hq,hw,hw'⟩,he⟩)
  · exact hnear.not_ge (P.strip_separated _ (H.tube p hp) _ hc)
  · have h := (P.metric w (P.strip_subset_tube
      ⟨hq,hw,hw'.le.trans (H.range _ hq).2⟩) (p,t)
      ⟨hp,(neg_neg_of_pos P.a_pos).le.trans ((H.pos p hp).le.trans ht),hR⟩).1
    rw [he,dist_self] at h
    have hz := (div_le_iff₀ P.metricConstant_pos).mp h
    rw [zero_mul] at hz
    have heq : w = (p,t) := dist_eq_zero.mp (le_antisymm hz dist_nonneg)
    subst w
    exact ht.not_gt hw'

theorem frontier_eq (hd : 0 < d) :
    frontier (P.subgraph u) = P.cap u '' frontier (P.proxy : Set (E d)) := by
  rw [(H.isOpen hd).frontier_eq,H.closure_eq]
  ext z
  constructor
  · rintro ⟨(hc | ⟨⟨p,t⟩,⟨hp,ht,hu⟩,rfl⟩),hn⟩
    · exact (hn (H.core_subset hc)).elim
    · change t ≤ u p at hu
      rcases hu.eq_or_lt with he | hl
      · subst t
        exact ⟨p,hp,rfl⟩
      · rw [P.strip_eq u H.pos] at hn
        exact (hn (Or.inr ⟨(p,t),⟨hp,ht,hl⟩,rfl⟩)).elim
  · rintro ⟨p,hp,rfl⟩
    refine ⟨Or.inr ⟨(p,u p),⟨hp,(H.pos p hp).le,le_rfl⟩,rfl⟩,
      H.outside p hp _ le_rfl ((H.range p hp).2.trans P.upper_R.le) ?_⟩
    unfold cap
    rw [dist_self,mul_zero]
    exact H.pos p hp

end ShortHeight
end RitzPk.Completion.Public.FixedFlowHeight
