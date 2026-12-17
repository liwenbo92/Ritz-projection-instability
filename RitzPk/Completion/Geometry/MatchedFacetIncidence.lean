import RitzPk.Completion.Geometry.MatchedSkeletonNull
import RitzPk.Completion.Geometry.PieceNormalClosedFields

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Matched
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open scoped Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem referenceFace_inter (M : MappedMesh Ω) (i : Fin M.n)
    (s t : Finset (Fin (d+1))) :
    M.referenceFace i s ∩ M.referenceFace i t=M.referenceFace i (s∩t) := by
  classical
  let b := FixedChart.referenceBasis M i
  ext ξ
  constructor
  · rintro ⟨hξs,hξt⟩
    change ξ ∈ convexHull ℝ (b '' (↑(s∩t) : Set (Fin (d+1))))
    change ξ ∈ convexHull ℝ (b '' (s : Set (Fin (d+1)))) at hξs
    change ξ ∈ convexHull ℝ (b '' (t : Set (Fin (d+1)))) at hξt
    have hs := (OrderedRefinement.mem_vertex_face_iff b (s : Set (Fin (d+1))) ξ).mp hξs
    have ht := (OrderedRefinement.mem_vertex_face_iff b (t : Set (Fin (d+1))) ξ).mp hξt
    apply (OrderedRefinement.mem_vertex_face_iff b (↑(s∩t) : Set (Fin (d+1))) ξ).mpr
    refine ⟨hs.1,?_⟩
    intro j hj
    by_cases hjs : j ∈ s
    · exact ht.2 j (fun hjt => hj (Finset.mem_inter.mpr ⟨hjs,hjt⟩))
    · exact hs.2 j hjs
  · intro hξ
    constructor
    · exact convexHull_mono (Set.image_mono (by
        intro j hj
        exact (Finset.mem_inter.mp hj).1)) hξ
    · exact convexHull_mono (Set.image_mono (by
        intro j hj
        exact (Finset.mem_inter.mp hj).2)) hξ

theorem physicalFace_inter (M : MappedMesh Ω) (i : Fin M.n)
    (s t : Finset (Fin (d+1))) :
    M.physicalFace i s ∩ M.physicalFace i t=M.physicalFace i (s∩t) := by
  ext x
  constructor
  · rintro ⟨⟨ξ,hξ,hξx⟩,⟨η,hη,hηx⟩⟩
    have he : ξ=η := FixedChart.forward_injOn M i
      (FixedChart.referenceFace_subset M i s hξ)
      (FixedChart.referenceFace_subset M i t hη) (hξx.trans hηx.symm)
    subst η
    refine ⟨ξ,?_,hξx⟩
    rw [← referenceFace_inter]
    exact ⟨hξ,hη⟩
  · rintro ⟨ξ,hξ,rfl⟩
    rw [← referenceFace_inter] at hξ
    exact ⟨⟨ξ,hξ.1,rfl⟩,⟨ξ,hξ.2,rfl⟩⟩

/-- A face through a regular point of a listed facet contains that
entire reference facet. Otherwise their proper intersection would put
the point in the literal originalSkeleton. -/
theorem facet_subset_of_face_at_regular_point (P : BoundaryPresentation Ω q)
    (i : Fin P.count) {x : E d} (hx : x ∉ P.originalSkeleton)
    (hxi : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (s : Finset (Fin (d+1)))
    (hxs : x ∈ P.realization.mesh.physicalFace (P.cell i) s) :
    P.face i ⊆ s := by
  classical
  by_contra hsub
  have hstrict : P.face i ∩ s ⊂ P.face i :=
    lt_of_le_of_ne Finset.inter_subset_left (by
      intro he
      apply hsub
      intro a ha
      have ha' : a ∈ P.face i ∩ s := by rwa [he]
      exact (Finset.mem_inter.mp ha').2)
  have hint : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i∩s) := by
    rw [← physicalFace_inter]
    exact ⟨hxi,hxs⟩
  apply hx
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨P.face i∩s,mem_iUnion.mpr ⟨hstrict,hint⟩⟩⟩

/-- AE-disjoint actual cells of positive volume cannot share a whole
cell as their face-to-face intersection. -/
theorem sharedFace_ne_univ (M : MappedMesh Ω) {i j : Fin M.n}
    (hij : i≠j) (s : Finset (Fin (d+1)))
    (hinter : (M.T i).cell ∩ (M.T j).cell=M.physicalFace i s) :
    s≠Finset.univ := by
  intro hs
  have hwhole : (M.T i).cell ∩ (M.T j).cell=(M.T i).cell := by
    rw [hinter,hs,FixedChart.physicalFace_univ]
  have hnull : volume (M.T i).cell=0 := by
    rw [← hwhole]
    exact M.aeDisjoint hij
  exact (ne_of_gt (Measure.measure_pos_of_nonempty_interior volume
    (M.interiorsNonempty i))) hnull

theorem facet_eq_of_subset_proper (P : BoundaryPresentation Ω q)
    (i : Fin P.count) (s : Finset (Fin (d+1)))
    (hsub : P.face i ⊆ s) (hs : s≠Finset.univ) : P.face i=s := by
  have hcard : s.card<(Finset.univ : Finset (Fin (d+1))).card :=
    Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ s) hs)
  apply Finset.eq_of_subset_of_card_le hsub
  rw [P.facet i]
  simp only [Finset.card_univ,Fintype.card_fin] at hcard
  omega

/-- Incident boundary facets agree as full actual physical sets away
from the union of their proper faces. Their parameter maps, volume
extensions, and listed indices need not be equal. -/
theorem incident_facets_eq_off_skeleton (P : BoundaryPresentation Ω q)
    {x : E d} (hx : x ∉ P.originalSkeleton)
    (i j : Fin P.count)
    (hxi : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (hxj : x ∈ P.realization.mesh.physicalFace (P.cell j) (P.face j)) :
    P.realization.mesh.physicalFace (P.cell i) (P.face i)=
      P.realization.mesh.physicalFace (P.cell j) (P.face j) := by
  classical
  by_cases hc : P.cell i=P.cell j
  · have hsubi : P.face i ⊆ P.face j :=
      facet_subset_of_face_at_regular_point P i hx hxi (P.face j) (by rwa [hc])
    have hsubj : P.face j ⊆ P.face i :=
      facet_subset_of_face_at_regular_point P j hx hxj (P.face i) (by rwa [← hc])
    rw [hc,Finset.Subset.antisymm hsubi hsubj]
  · obtain ⟨s,t,hs,ht⟩ := P.realization.faceToFace (P.cell i) (P.cell j) hc
    have hcelli : x ∈ (P.realization.mesh.T (P.cell i)).cell := by
      obtain ⟨ξ,hξ,rfl⟩ := hxi
      exact (P.realization.mesh.T (P.cell i)).mapsForward
        (FixedChart.referenceFace_subset _ _ _ hξ)
    have hcellj : x ∈ (P.realization.mesh.T (P.cell j)).cell := by
      obtain ⟨ξ,hξ,rfl⟩ := hxj
      exact (P.realization.mesh.T (P.cell j)).mapsForward
        (FixedChart.referenceFace_subset _ _ _ hξ)
    have hxs : x ∈ P.realization.mesh.physicalFace (P.cell i) s := by
      rw [← hs]
      exact ⟨hcelli,hcellj⟩
    have hxt : x ∈ P.realization.mesh.physicalFace (P.cell j) t := by
      rw [← ht]
      exact ⟨hcelli,hcellj⟩
    have hsi := facet_eq_of_subset_proper P i s
      (facet_subset_of_face_at_regular_point P i hx hxi s hxs)
      (sharedFace_ne_univ P.realization.mesh hc s hs)
    have htj := facet_eq_of_subset_proper P j t
      (facet_subset_of_face_at_regular_point P j hx hxj t hxt)
      (sharedFace_ne_univ P.realization.mesh (Ne.symm hc) t (by rwa [inter_comm]))
    rw [hsi,htj,← hs,← ht]

/-- Local single-carrier conclusion from the finite closed cover.
This does not assert a differentiable boundary; the later normal
producer derives that regularity using the actual chosen facet. -/
theorem exists_frontier_neighborhood_in_facet (P : BoundaryPresentation Ω q)
    {x : E d} (hx : x ∉ P.originalSkeleton) (i : Fin P.count)
    (hxi : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i)) :
    ∃ N : Set (E d), IsOpen N ∧ x ∈ N ∧
      frontier (Ω : Set (E d)) ∩ N ⊆
        P.realization.mesh.physicalFace (P.cell i) (P.face i) := by
  classical
  let F : Fin P.count → Set (E d) :=
    fun j => P.realization.mesh.physicalFace (P.cell j) (P.face j)
  let K : Set (E d) := ⋃ j : Fin P.count, if F j=F i then ∅ else F j
  have hK : IsClosed K := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases he : F j=F i
    · simp only [if_pos he]
      exact isClosed_empty
    · simp only [if_neg he]
      exact (MixedJoinNormalData.originalFace_isCompact (P := P) j).isClosed
  have hxK : x ∉ K := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases he : F j=F i
    · simpa only [if_pos he,mem_empty_iff_false] using hj
    · have hxj : x ∈ F j := by simpa only [if_neg he] using hj
      exact he (incident_facets_eq_off_skeleton P hx j i hxj hxi)
  refine ⟨Kᶜ,hK.isOpen_compl,hxK,?_⟩
  rintro y ⟨hy,hyK⟩
  have hyCover : y ∈ ⋃ j : Fin P.count, F j := by
    change y ∈ ⋃ j, P.realization.mesh.physicalFace (P.cell j) (P.face j)
    rw [P.cover]
    exact hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hyCover
  by_cases he : F j=F i
  · rw [he] at hj
    exact hj
  · exfalso
    apply hyK
    exact mem_iUnion.mpr ⟨j,by simpa only [if_neg he] using hj⟩

end RitzPk.Completion.Geometry.Matched
