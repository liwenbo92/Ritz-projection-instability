import RitzPk.PassageV9Cut
noncomputable section
set_option autoImplicit false
namespace RitzPk.PassageV09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Geometry Set Metric Filter
open scoped Topology BigOperators RealInnerProductSpace
variable {d n m : ℕ} {p : Plane d}

theorem window (a b j : ℕ) :
    let n := a+b*j
    let t := dyadic (linearLevel a b (6*j))
    2*r n^2 ≤ t ∧ t = (dyadic (5*a+12))⁻¹*r n^2 := by
  intro n t
  have he : r n^2 = dyadic (5*a+12) * t := by
    unfold r x t dyadic
    rw [← pow_mul,← pow_mul,← pow_add]
    congr 1
    unfold linearLevel n
    ring
  rw [he,inv_mul_cancel_left₀ (dyadic_pos _).ne']
  have hu : dyadic (5*a+12) ≤ 1/2 :=
    (dyadic_le_of_le (show 1 ≤ 5*a+12 by omega)).trans (by norm_num [dyadic])
  have hp : 0 < t := dyadic_pos _
  exact ⟨by nlinarith,rfl⟩

theorem loss (Q : ConnectedClearanceHierarchy (domain d)) (C : ℝ) (i : ℕ) :
    ∃ j ≥ i, C * Q.scale j <
      hausdorffDist (frontier (Q.domain j : Set (Plane d))) (frontier (domain d : Set (Plane d))) := by
  let a := Q.start
  let b := Q.skip
  let L := (dyadic (5*a+12))⁻¹
  have ht : Tendsto (fun j : ℕ => r (a+b*j)) atTop (𝓝 0) := by
    have hm : Tendsto (fun j : ℕ => a+b*j+2) atTop atTop := by
      apply tendsto_atTop_mono (f := id) _ tendsto_id
      intro j
      have h := Nat.mul_le_mul_right j (show 1 ≤ b from Q.skip_pos)
      change j ≤ _
      omega
    simpa [r,x,Function.comp_def] using (dyadic_tendsto_zero.comp hm).pow 3
  have hlim : ∀ᶠ j in atTop, C*L*r (a+b*j) < 1 :=
    ((ht.const_mul (C*L)).eventually (gt_mem_nhds (by simp)))
  have hseed : ∀ᶠ j in atTop, Q.seed 1 ≤ 0 ∨ 4*r (a+b*j) ≤ Q.seed 1 := by
    rcases le_or_gt (Q.seed 1) 0 with h|h
    · exact Eventually.of_forall fun _ => Or.inl h
    filter_upwards [(ht.const_mul 4).eventually (gt_mem_nhds (by simpa using h))] with j hj
    exact Or.inr hj.le
  obtain ⟨l,hl,hc,hy⟩ := ((eventually_ge_atTop i).and (hlim.and hseed)).exists
  let j := 6*l
  let n := a+b*l
  have hr := (bounds n).2.2.1
  have hw : 2*r n^2 ≤ Q.scale j ∧ Q.scale j = L*r n^2 := window a b l
  refine ⟨j,by unfold j; omega,?_⟩
  have hin : (Q.domain j : Set (Plane d)) ⊆ (domain d : Set (Plane d)) :=
    subset_closure.trans (Q.inside j)
  have hb (z) (hz : z ∈ (Q.domain j : Set (Plane d))) :
      ball z (Q.scale j) ⊆ (domain d : Set (Plane d)) := by
    have h := subset_closure (Q.domain_subset_base j hz)
    exact (ball_subset_of_clearance (Q.base.truncation_frontier_nonempty j)
      (Q.base.inside_truncation j h) (Q.base.clearance j h)).trans (fun _ h => h.1)
  have hcut := cutoff hw.1 hin hb (Q.connected j).isPreconnected (Q.seed_in_domain j) hy
  have he := top_mem d n
  have hs := Q.domain_frontier_nonempty j
  have hd : r n ≤ infDist (topPt d n) (frontier (Q.domain j : Set (Plane d))) :=
    (le_infDist hs).mpr fun z hz => hcut z (frontier_subset_closure hz)
  rw [hausdorffDist_comm]
  apply lt_of_lt_of_le _ (hd.trans (infDist_le_hausdorffDist_of_mem he
    (hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_,he⟩ hs
      ((bounded d).closure.subset frontier_subset_closure) ((Q.domain_bounded j).closure.subset frontier_subset_closure))))
  rw [hw.2]
  calc
    _ = C*L*r n*r n := by ring
    _ < 1*r n := mul_lt_mul_of_pos_right hc hr
    _ = _ := one_mul _

theorem passage (d : ℕ) :
    Bornology.IsBounded (domain d : Set (Plane d)) ∧ IsConnected (domain d : Set (Plane d)) ∧
    Nonempty (ConnectedClearanceHierarchy (domain d)) ∧
    ∀ Q : ConnectedClearanceHierarchy (domain d), ¬ ∃ C : ℝ, ∀ᶠ j in atTop,
      hausdorffDist (frontier (Q.domain j : Set (Plane d))) (frontier (domain d : Set (Plane d))) ≤
        C*Q.scale j := by
  obtain ⟨_,_,h⟩ := uniform_connected_clearance_hierarchy_exists (show 0 < d+2 by omega)
  obtain ⟨Q,_⟩ := h (domain d) (connected d)
  refine ⟨bounded d,connected d,⟨Q⟩,?_⟩
  rintro Y ⟨C,hC⟩
  obtain ⟨i,hi⟩ := eventually_atTop.mp hC
  obtain ⟨j,hj,hj'⟩ := loss Y C i
  exact hj'.not_ge (hi j hj)
end RitzPk.PassageV09
