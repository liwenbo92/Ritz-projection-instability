import RitzPk.ShellV9Outer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.FitV9.Shell
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public
open scoped Classical Topology RealInnerProductSpace
variable {d : ℕ}

open Presentation Presentation.Refinement
variable {N q : ℕ} {B : Data (region d) q N}

theorem side_frontier (i : Fin d) {x} (hx : x ∈ side i) :
    x ∈ frontier (region d : Set (E d)) := by
  have hn := normal i hx
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • e i ∈ (region d : Set (E d)) :=
    Matched.outwardNormal_eventually_ray_inside hn (by
      rw [inner_neg_left,real_inner_self_eq_norm_sq]
      simp [e])
  have ht : Tendsto (fun t : ℝ => x + t • e i) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • e i) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  refine ⟨mem_closure_of_tendsto ht hi,fun h => ?_⟩
  apply (interior_subset h).2
  intro j
  by_cases he : j = i
  · rw [he,hx.1,abs_one]
  exact (hx.2 j he).le

theorem approach {i j : Fin d} (h : i ≠ j) : e i + e j ∈ closure (side i) := by
  let f : ℝ → E d := fun t => e i + (1-t) • e j
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (e i + e j)) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa only [show f 0 = e i + e j by simp [f]] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with t (ht : 0 < t) (ht' : t < 1)
  refine ⟨by simp [f,e,h],?_⟩
  intro k hk
  by_cases he : k = j
  · subst k
    simp [f,e,h.symm,abs_of_pos (sub_pos.mpr ht'),ht]
  simp [f,e,hk,he]

theorem branch (hd : 2 ≤ d) (hq : 1 ≤ q) (J : Incident B) (i : Fin d) {x}
    (hx : x ∈ closure (side i)) :
    ∃ σ ∈ B.facets, x ∈ B.β '' face σ ∧ J.branch σ x = -e i := by
  obtain ⟨P,⟨H⟩⟩ := Presentation.realize hd hq B
  let C := fun σ => {z ∈ B.β '' face σ | J.branch σ z = -e i}
  have hc : IsClosed (⋃ σ ∈ B.facets, C σ) := by
    apply B.facets.finite_toSet.isClosed_biUnion
    intro σ hσ
    exact ((face_compact σ).image_of_continuousOn (B.continuous.mono
      (face_subset hσ))).isClosed.isClosed_eq (J.continuous _ hσ) continuousOn_const
  have hs : side i ⊆ ⋃ σ ∈ B.facets, C σ := by
    intro z hz
    obtain ⟨u,hu,he⟩ := B.image.symm.subset (side_frontier i hz)
    obtain ⟨σ,hσ,hm⟩ := mem_iUnion₂.mp hu
    have ha : z ∈ B.β '' face σ := ⟨u,hm,he⟩
    obtain ⟨a,ha',ht⟩ := mem_iUnion₂.mp ((H.cover_physical (by omega) σ hσ).subset ha)
    have hb := (H.branch_eq hd hq J a ht).symm.trans
      (PieceNormal.closedPieceNormal_eq_of_isOutwardNormal P a ht (normal i hz))
    rw [ha'] at hb
    exact mem_iUnion₂.mpr ⟨σ,hσ,ha,hb⟩
  obtain ⟨σ,hσ,h⟩ := mem_iUnion₂.mp (closure_minimal hs hc hx)
  exact ⟨σ,hσ,h⟩

end RitzPk.FitV9.Shell
end
