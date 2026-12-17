import RitzPk.Completion.Geometry.MatchedFacetIncidence
import RitzPk.Completion.Geometry.InverseRepresentatives
import RitzPk.Completion.Geometry.MatchedBoundarySides
import RitzMain.Analysis.AffineCellGradient

/-! Local hypersurface coordinates without a global reference triangulation. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.LocalFacet
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory Filter
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

def skeleton (M : MappedMesh D) : Set (E d) :=
  ⋃ i, ⋃ s : Finset (Fin (d+1)), ⋃ (_ : s.card < d), M.physicalFace i s

theorem null (hd : 2 ≤ d) (R : FixedRealization D) :
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) (skeleton R.mesh) = 0 := by
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro s
  apply measure_iUnion_null
  intro hs
  exact Matched.physical_face_hausdorff_null hd R i s hs

variable (M : MappedMesh D) {x : E d}

theorem dimension (hx : x ∉ skeleton M) {i : Fin M.n} {s : Finset (Fin (d+1))}
    (h : x ∈ M.physicalFace i s) : d ≤ s.card := by
  by_contra! hl
  exact hx (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hl,h⟩⟩⟩)

theorem proper (i : Fin M.n) (s : Finset (Fin (d+1)))
    (hs : M.physicalFace i s ⊆ frontier (D : Set (E d))) : s ≠ Finset.univ := by
  intro he
  rw [he, FixedChart.physicalFace_univ] at hs
  obtain ⟨z,hz⟩ := M.interiorsNonempty i
  have hf := hs (interior_subset hz)
  rw [D.isOpen.frontier_eq] at hf
  exact hf.2 (M.interiorsFit i hz)

theorem proper_card {s : Finset (Fin (d+1))} (hs : s ≠ Finset.univ) : s.card ≤ d := by
  have h := Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ s) hs)
  simpa using h

theorem unique_face (hx : x ∉ skeleton M) {i : Fin M.n} {s t : Finset (Fin (d+1))}
    (hs : s ≠ Finset.univ) (ht : t ≠ Finset.univ)
    (h : x ∈ M.physicalFace i s) (h' : x ∈ M.physicalFace i t) : s = t := by
  have hin : x ∈ M.physicalFace i (s ∩ t) := by
    rw [← Matched.physicalFace_inter]
    exact ⟨h,h'⟩
  have hc := dimension M hx hin
  exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left ((proper_card hs).trans hc)).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right ((proper_card ht).trans hc))

theorem face_subset (i : Fin M.n) (s : Finset (Fin (d+1))) :
    M.physicalFace i s ⊆ (M.T i).cell := by
  rintro _ ⟨ξ,hξ,rfl⟩
  exact (M.T i).mapsForward (FixedChart.referenceFace_subset M i s hξ)

theorem boundary_germ (hf : M.FaceToFace) (hb : M.BoundaryFitted)
    (hx : x ∉ skeleton M) {i : Fin M.n} {s : Finset (Fin (d+1))}
    (hi : x ∈ M.physicalFace i s) (hs : M.physicalFace i s ⊆ frontier (D : Set (E d))) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier (D : Set (E d)) → y ∈ M.physicalFace i s := by
  have h (j : Fin M.n) (t : Finset (Fin (d+1))) :
      ∀ᶠ y in 𝓝 x, M.physicalFace j t ⊆ frontier (D : Set (E d)) →
        y ∈ M.physicalFace j t → y ∈ M.physicalFace i s := by
    by_cases hj : x ∈ M.physicalFace j t
    · filter_upwards with y ht hy
      by_cases he : i = j
      · subst j
        rw [unique_face M hx (proper M i s hs) (proper M i t ht) hi hj]
        exact hy
      obtain ⟨u,v,hu,hv⟩ := hf i j he
      have hxij : x ∈ (M.T i).cell ∩ (M.T j).cell :=
        ⟨face_subset M i s hi,face_subset M j t hj⟩
      have hu' := Matched.sharedFace_ne_univ M he u hu
      have hv' := Matched.sharedFace_ne_univ M (Ne.symm he) v ((inter_comm _ _).trans hv)
      have es := unique_face M hx (proper M i s hs) hu' hi (hu ▸ hxij)
      have et := unique_face M hx (proper M j t ht) hv' hj (hv ▸ hxij)
      rw [es,← hu,hv,← et]
      exact hy
    · have hc : IsClosed (M.physicalFace j t) := by
        have hr : IsCompact (M.referenceFace j t) :=
          (t.finite_toSet.image (M.vertices j)).isCompact_convexHull ℝ
        exact (hr.image_of_continuousOn ((M.T j).forwardCont.mono
          (FixedChart.referenceFace_subset M j t))).isClosed
      filter_upwards [hc.isOpen_compl.mem_nhds hj] with y hy _ hyt
      exact (hy hyt).elim
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (h j))] with y hy hfront
  obtain ⟨j,t,hjt,ht⟩ := hb y hfront
  exact hy j t ht hjt

/-- Near an off-skeleton point exactly one barycentric inequality is active. -/
theorem active (hx : x ∉ skeleton M) {i : Fin M.n} {s : Finset (Fin (d+1))}
    (hs : s ≠ Finset.univ) (h : x ∈ M.physicalFace i s) :
    ∃ a : E d →ᵃ[ℝ] ℝ, ∃ p : E d, a p = 1 ∧
      (∀ z ∈ M.referenceFace i s, a z = 0) ∧
      ∀ᶠ z in 𝓝 ((M.T i).inverse x), 0 ≤ a z →
        z ∈ (M.T i).refCell ∧ (a z = 0 → z ∈ M.referenceFace i s) := by
  let b := FixedChart.referenceBasis M i
  obtain ⟨v,hv'⟩ : ∃ v, v ∉ s := by
    by_contra! h
    exact hs (Finset.eq_univ_of_forall h)
  obtain ⟨ξ,hξ,rfl⟩ := h
  have hr := FixedChart.referenceFace_subset M i s hξ
  have hh : ξ ∈ convexHull ℝ (range b) := by
    change ξ ∈ affineBasisHull (FixedChart.referenceBasis M i)
    rw [FixedChart.referenceBasis_hull]
    exact hr
  have hzero (z : E d) (hz : z ∈ M.referenceFace i s) : b.coord v z = 0 :=
    ((OrderedRefinement.mem_vertex_face_iff b (s : Set (Fin (d+1))) z).mp hz).2 v hv'
  refine ⟨b.coord v,b v,by simp [AffineBasis.coord_apply],hzero,?_⟩
  rw [(M.T i).leftInverse hr]
  have heq : s = Finset.univ.erase v := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => hv' (h ▸ hj),Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,Fintype.card_fin,
        Nat.add_sub_cancel]
      exact dimension M hx (show (M.T i).forward ξ ∈ M.physicalFace i s from ⟨_,hξ,rfl⟩)
  have hpos (w : Fin (d+1)) : ∀ᶠ z in 𝓝 ξ, w ≠ v → 0 < b.coord w z := by
    by_cases he : w = v
    · exact Eventually.of_forall (fun _ hn => (hn he).elim)
    have hw : w ∈ s := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨he,Finset.mem_univ w⟩
    have hp : 0 < b.coord w ξ := by
      apply lt_of_le_of_ne (AffineInterpolation.coord_nonneg b hh w)
      intro heq
      have hm : ξ ∈ M.referenceFace i (s.erase w) := by
        apply (OrderedRefinement.mem_vertex_face_iff b (↑(s.erase w) : Set (Fin (d+1))) ξ).mpr
        refine ⟨hh,?_⟩
        intro j hj
        by_cases hjw : j = w
        · exact hjw.symm ▸ heq.symm
        · exact ((OrderedRefinement.mem_vertex_face_iff b (s : Set (Fin (d+1))) ξ).mp hξ).2 j
            (fun hj' => hj (Finset.mem_erase.mpr ⟨hjw,hj'⟩))
      have hc := dimension M hx (show (M.T i).forward ξ ∈ M.physicalFace i (s.erase w) from
        ⟨ξ,hm,rfl⟩)
      have hs' := proper_card hs
      rw [Finset.card_erase_of_mem hw] at hc
      have hp' : 0 < s.card := Finset.card_pos.mpr ⟨w,hw⟩
      omega
    filter_upwards [(b.coord w).continuous_of_finiteDimensional.continuousAt.eventually
      (lt_mem_nhds hp)] with z hz _
    exact hz
  filter_upwards [eventually_all.mpr hpos] with z hz hvz
  have hmem : z ∈ convexHull ℝ (range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    intro w
    by_cases hw : w = v
    · subst w
      exact hvz
    exact (hz w hw).le
  refine ⟨by rw [← FixedChart.referenceBasis_hull]; exact hmem,?_⟩
  intro he
  apply (OrderedRefinement.mem_vertex_face_iff b (s : Set (Fin (d+1))) z).mpr
  refine ⟨hmem,?_⟩
  intro j hj
  have hjv : j = v := by
    by_contra hn
    apply hj
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩
  subst j
  exact he

end RitzPk.Completion.Geometry.LocalFacet
