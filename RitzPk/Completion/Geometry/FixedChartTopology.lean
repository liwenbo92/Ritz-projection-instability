import RitzMain.Geometry.SimplexFaceCut
import RitzPk.Completion.Core.Domains
import RitzPk.Completion.Geometry.HostNullTransport
import RitzMain.Geometry.SimplexBoundaryComplex
import RitzMain.Analysis.SimplicialAffineP1

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedChart
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set MeasureTheory
open scoped Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The literal reference vertices, before any subdivision or sorting. -/
def referenceBasis (M : MappedMesh D) (i : Fin M.n) :
    AffineBasis (Fin (d+1)) ℝ (E d) :=
  ⟨M.vertices i, M.independent i,
    (M.independent i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩

theorem referenceBasis_hull (M : MappedMesh D) (i : Fin M.n) :
    affineBasisHull (referenceBasis M i) = (M.T i).refCell :=
  (M.refSimplex i).symm

theorem referenceFace_subset (M : MappedMesh D) (i : Fin M.n)
    (s : Finset (Fin (d+1))) : M.referenceFace i s ⊆ (M.T i).refCell := by
  rw [M.refSimplex i]
  apply convexHull_mono
  rintro _ ⟨j, hj, rfl⟩
  exact mem_range_self j

theorem forward_image (M : MappedMesh D) (i : Fin M.n) :
    (M.T i).forward '' (M.T i).refCell = (M.T i).cell := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (M.T i).mapsForward hx
  · intro y hy
    exact ⟨(M.T i).inverse y, (M.T i).mapsInverse hy, (M.T i).rightInverse hy⟩

theorem physicalFace_univ (M : MappedMesh D) (i : Fin M.n) :
    M.physicalFace i Finset.univ = (M.T i).cell := by
  rw [MappedMesh.physicalFace, MappedMesh.referenceFace, Finset.coe_univ,
    Set.image_univ, ← M.refSimplex i, forward_image]

theorem forward_injOn (M : MappedMesh D) (i : Fin M.n) :
    InjOn (M.T i).forward (M.T i).refCell := by
  intro x hx y hy he
  simpa only [(M.T i).leftInverse hx, (M.T i).leftInverse hy] using
    congrArg (M.T i).inverse he

/-- A vertex face containing a genuine reference-interior point is the
whole original simplex, including in every possible face codimension. -/
theorem referenceFace_eq_univ_of_interior (M : MappedMesh D) (i : Fin M.n)
    (s : Finset (Fin (d+1))) {x : E d}
    (hx : x ∈ interior (M.T i).refCell) (hxs : x ∈ M.referenceFace i s) :
    s = Finset.univ := by
  have hxpos : ∀ j, 0 < (referenceBasis M i).coord j x := by
    rw [← referenceBasis_hull M i] at hx
    simpa only [affineBasisHull, (referenceBasis M i).interior_convexHull,
      Set.mem_setOf_eq] using hx
  apply Finset.eq_univ_of_forall
  intro j
  by_contra hj
  have hz := RitzMain.Geometry.OrderedRefinement.coord_eq_zero_on_vertex_face (referenceBasis M i)
    (s : Set (Fin (d+1))) hxs hj
  exact (ne_of_gt (hxpos j)) hz

theorem physicalFace_eq_univ_of_reference_interior (M : MappedMesh D)
    (i : Fin M.n) (s : Finset (Fin (d+1))) {x : E d}
    (hx : x ∈ interior (M.T i).refCell)
    (hy : (M.T i).forward x ∈ M.physicalFace i s) : s = Finset.univ := by
  obtain ⟨z, hz, he⟩ := hy
  have hzx : z = x := forward_injOn M i (referenceFace_subset M i s hz)
    (interior_subset hx) he
  exact referenceFace_eq_univ_of_interior M i s hx (hzx ▸ hz)

/-- The complete closed cells other than the parent miss the image of
its reference interior.  No affine physical chart is needed. -/
theorem referenceInterior_misses_other (M : MappedMesh D)
    (hface : M.FaceToFace) (i j : Fin M.n) (hij : i ≠ j)
    {x : E d} (hx : x ∈ interior (M.T i).refCell) :
    (M.T i).forward x ∉ (M.T j).cell := by
  intro hy
  obtain ⟨s, t, hinter, _⟩ := hface i j hij
  have hys : (M.T i).forward x ∈ M.physicalFace i s := by
    rw [← hinter]
    exact ⟨(M.T i).mapsForward (interior_subset hx), hy⟩
  have hs := physicalFace_eq_univ_of_reference_interior M i s hx hys
  have hwhole : (M.T i).cell ∩ (M.T j).cell = (M.T i).cell := by
    rw [hinter, hs, physicalFace_univ]
  have hnull : volume (M.T i).cell = 0 := by
    rw [← hwhole]
    exact M.aeDisjoint hij
  exact (ne_of_gt ((isOpen_interior.measure_pos volume (M.interiorsNonempty i)).trans_le
    (measure_mono interior_subset))) hnull

/-- Boundary fitting is used for the actual open set, including cracks.
It prevents an interior reference point from lying on its frontier. -/
theorem referenceInterior_misses_frontier (M : MappedMesh D)
    (hface : M.FaceToFace) (hboundary : M.BoundaryFitted)
    (i : Fin M.n) {x : E d} (hx : x ∈ interior (M.T i).refCell) :
    (M.T i).forward x ∉ frontier (D : Set (E d)) := by
  intro hy
  obtain ⟨j, s, hys, hfrontier⟩ := hboundary _ hy
  by_cases hji : j = i
  · subst j
    have hs := physicalFace_eq_univ_of_reference_interior M i s hx hys
    rw [hs, physicalFace_univ] at hfrontier
    obtain ⟨z, hz⟩ := M.interiorsNonempty i
    have hzD := M.interiorsFit i hz
    have hzfront := hfrontier (interior_subset hz)
    rw [frontier, D.isOpen.interior_eq] at hzfront
    exact hzfront.2 hzD
  · have hyj : (M.T i).forward x ∈ (M.T j).cell := by
      obtain ⟨z, hz, he⟩ := hys
      rw [← he]
      exact (M.T j).mapsForward (referenceFace_subset M j s hz)
    exact referenceInterior_misses_other M hface i j (Ne.symm hji) hx hyj

/-- The finite closed partition supplies the missing physical open
neighborhood; the theorem is not a general invariance-of-domain lemma. -/
theorem maps_referenceInterior (M : MappedMesh D)
    (hface : M.FaceToFace) (hboundary : M.BoundaryFitted) (i : Fin M.n) :
    MapsTo (M.T i).forward (interior (M.T i).refCell) (interior (M.T i).cell) := by
  classical
  intro x hx
  let y := (M.T i).forward x
  have hyCell : y ∈ (M.T i).cell := (M.T i).mapsForward (interior_subset hx)
  have hyClosure : y ∈ closure (D : Set (E d)) := by
    rw [M.cover]
    exact mem_iUnion.mpr ⟨i, hyCell⟩
  have hyD : y ∈ (D : Set (E d)) := by
    by_contra hyNot
    apply referenceInterior_misses_frontier M hface hboundary i hx
    rw [frontier, D.isOpen.interior_eq]
    exact ⟨hyClosure, hyNot⟩
  let K : Set (E d) := ⋃ j : Fin M.n, if j = i then ∅ else (M.T j).cell
  have hK : IsClosed K := by
    apply isClosed_iUnion_of_finite
    intro j
    by_cases hji : j = i
    · simp only [if_pos hji]
      exact isClosed_empty
    · simp only [if_neg hji]
      exact (M.T j).compactCell.isClosed
  have hyK : y ∉ K := by
    intro hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    by_cases hji : j = i
    · simpa only [if_pos hji, mem_empty_iff_false] using hj
    · have hyj : y ∈ (M.T j).cell := by simpa only [if_neg hji] using hj
      exact referenceInterior_misses_other M hface i j (Ne.symm hji) hx hyj
  have hsub : (D : Set (E d)) ∩ Kᶜ ⊆ (M.T i).cell := by
    intro z hz
    have hzC : z ∈ closure (D : Set (E d)) := subset_closure hz.1
    rw [M.cover] at hzC
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzC
    by_cases hji : j = i
    · simpa only [hji] using hj
    · exfalso
      apply hz.2
      exact mem_iUnion.mpr ⟨j, by simpa only [if_neg hji] using hj⟩
  exact interior_maximal hsub (D.isOpen.inter hK.isOpen_compl) ⟨hyD, hyK⟩

/-- Every open subset of the original reference interior has an open
physical image, by the actual inverse's relative continuity. -/
theorem isOpen_image (M : MappedMesh D) (hface : M.FaceToFace)
    (hboundary : M.BoundaryFitted) (i : Fin M.n)
    {U : Set (E d)} (hU : IsOpen U) (hUref : U ⊆ interior (M.T i).refCell) :
    IsOpen ((M.T i).forward '' U) := by
  have he : (M.T i).forward '' U =
      interior (M.T i).cell ∩ (M.T i).inverse ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨maps_referenceInterior M hface hboundary i (hUref hx), ?_⟩
      simpa only [mem_preimage, (M.T i).leftInverse (interior_subset (hUref hx))] using hx
    · rintro ⟨hy, hinv⟩
      exact ⟨(M.T i).inverse y, hinv, (M.T i).rightInverse (interior_subset hy)⟩
  rw [he]
  exact ((M.T i).inverseCont.mono interior_subset).isOpen_inter_preimage
    isOpen_interior hU

/-- A full-dimensional reference subcell really has nonempty ordinary
physical interior, even if it meets the old reference boundary. -/
theorem image_interior_nonempty (M : MappedMesh D) (hface : M.FaceToFace)
    (hboundary : M.BoundaryFitted) (i : Fin M.n)
    {S : Set (E d)} (hS : S ⊆ (M.T i).refCell) (hne : (interior S).Nonempty) :
    (interior ((M.T i).forward '' S)).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨(M.T i).forward x, ?_⟩
  have hopen := isOpen_image M hface hboundary i isOpen_interior (interior_mono hS)
  exact interior_maximal (Set.image_mono interior_subset) hopen (mem_image_of_mem _ hx)

/-- Images of reference-interior points belong to the ordinary interior
of the actual image of every contained reference set. -/
theorem image_interior_subset (M : MappedMesh D) (hface : M.FaceToFace)
    (hboundary : M.BoundaryFitted) (i : Fin M.n)
    {S : Set (E d)} (hS : S ⊆ (M.T i).refCell) :
    (M.T i).forward '' interior S ⊆ interior ((M.T i).forward '' S) :=
  interior_maximal (Set.image_mono interior_subset)
    (isOpen_image M hface hboundary i isOpen_interior (interior_mono hS))

/-- For a strictly interior reference set, the actual original charts
give both directions of the ordinary interior identity. -/
theorem image_interior_of_inside (M : MappedMesh D) (hface : M.FaceToFace)
    (hboundary : M.BoundaryFitted) (i : Fin M.n)
    {S : Set (E d)} (hS : S ⊆ interior (M.T i).refCell) :
    (M.T i).forward '' interior S = interior ((M.T i).forward '' S) := by
  apply Set.Subset.antisymm
  · exact image_interior_subset M hface hboundary i (hS.trans interior_subset)
  · intro y hy
    obtain ⟨x, hxS, hxy⟩ := interior_subset hy
    have hxref := hS hxS
    have hopen : IsOpen (interior (M.T i).refCell ∩
        (M.T i).forward ⁻¹' interior ((M.T i).forward '' S)) :=
      ((M.T i).forwardCont.mono interior_subset).isOpen_inter_preimage
        isOpen_interior isOpen_interior
    have hsub : interior (M.T i).refCell ∩
        (M.T i).forward ⁻¹' interior ((M.T i).forward '' S) ⊆ S := by
      intro z hz
      obtain ⟨w, hw, he⟩ := interior_subset hz.2
      have hwz := forward_injOn M i (interior_subset (hS hw)) (interior_subset hz.1) he
      exact hwz ▸ hw
    have hxint : x ∈ interior S :=
      interior_maximal hsub hopen ⟨hxref, by simpa only [mem_preimage, hxy] using hy⟩
    exact ⟨x, hxint, hxy⟩

/-- A physical frontier point comes from the actual reference frontier.
Only the forward interior inclusion is needed for this direction. -/
theorem image_frontier_subset (M : MappedMesh D) (hface : M.FaceToFace)
    (hboundary : M.BoundaryFitted) (i : Fin M.n)
    {S : Set (E d)} (hS : S ⊆ (M.T i).refCell) (hc : IsCompact S) :
    frontier ((M.T i).forward '' S) ⊆ (M.T i).forward '' frontier S := by
  have hfc : IsCompact ((M.T i).forward '' S) :=
    hc.image_of_continuousOn ((M.T i).forwardCont.mono hS)
  intro y hy
  rw [frontier, hfc.isClosed.closure_eq] at hy
  obtain ⟨x, hx, hxy⟩ := hy.1
  refine ⟨x, ?_, hxy⟩
  rw [frontier, hc.isClosed.closure_eq]
  refine ⟨hx, ?_⟩
  intro hxint
  exact hy.2 (image_interior_subset M hface hboundary i hS ⟨x, hxint, hxy⟩)

theorem cell_frontier_subset (M : MappedMesh D) (hface : M.FaceToFace)
    (hboundary : M.BoundaryFitted) (i : Fin M.n) :
    frontier (M.T i).cell ⊆ (M.T i).forward '' frontier (M.T i).refCell := by
  have h := image_frontier_subset M hface hboundary i Subset.rfl
    (Host.chart_ref_compact (M.T i))
  simpa only [forward_image] using h

/-- Closed-cell chart normalization is enough for physical frontier
nullity; no derivative or ambient Lipschitz extension is used. -/
theorem cell_frontier_null (R : FixedRealization D) (i : Fin R.mesh.n) :
    volume (frontier (R.mesh.T i).cell) = 0 := by
  have hL := R.chartBiLipschitz i
  have hLip : LipschitzOnWith ⟨R.chartBound i, hL.1.le⟩
      (R.mesh.T i).forward (R.mesh.T i).refCell := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (hL.2 x hx y hy).2
  have hconvex : Convex ℝ (R.mesh.T i).refCell := by
    rw [R.mesh.refSimplex i]
    exact convex_convexHull ℝ _
  have hRefNull : volume (frontier (R.mesh.T i).refCell) = 0 :=
    hconvex.addHaar_frontier volume
  have hRefSub : frontier (R.mesh.T i).refCell ⊆ (R.mesh.T i).refCell :=
    frontier_subset_closure.trans_eq (Host.chart_ref_compact (R.mesh.T i)).isClosed.closure_eq
  exact measure_mono_null (cell_frontier_subset R.mesh R.faceToFace R.boundaryFitted i)
    (Host.chart_image_null (R.mesh.T i) hLip hRefSub hRefNull)

theorem cell_interior_ae_eq (R : FixedRealization D) (i : Fin R.mesh.n) :
    interior (R.mesh.T i).cell =ᵐ[volume] (R.mesh.T i).cell :=
  interior_ae_eq_of_null_frontier (cell_frontier_null R i)

end RitzPk.Completion.Geometry.FixedChart
