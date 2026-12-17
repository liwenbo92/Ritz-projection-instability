import RitzPk.Completion.Geometry.FixedHostReplacementFaces
import RitzPk.Completion.Geometry.CompactFrontierDiameter
import RitzPk.Completion.Public.OneHostInterface

/-!
# Exact nonlinear one-host replacement geometry

Every original whole reference boundary facet has an owner in the actual
filling. The literal mixed mesh is boundary fitted on the same open set
and has the original full shared-face maps. Its maximum lies between
one half of the original maximum and that maximum, even though the host
image is nonlinear and need not be convex. Its minimum cannot increase.

The final constructor fills the unchanged original OneHostReplacement
record. Its input is an actual finite reference filling containing the
old boundary complex; no replacement, source certificate or schedule is
assumed. Instability and clock assembly are separate duties.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set MeasureTheory Metric
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

section Filling
variable (R : FixedRealization D) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (referenceOpen R.mesh host))

/-- Every nonempty proper original face is retained as one complete
face of an actual inserted top cell. -/
theorem wholeProperFaces
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex)
    (s : Finset (Fin (d+1))) (hsne : s.Nonempty) (hsproper : s≠Finset.univ) :
    ∃ j t,((mesh R host N).T j).cell⊆(R.mesh.T host).cell ∧
      (mesh R host N).physicalFace j t=R.mesh.physicalFace host s := by
  let b := FixedChart.referenceBasis R.mesh host
  let f : Finset (E d) := s.image b
  have hfN : f∈N.complex.faces := original_boundary_face_mem R host N hboundary s hsne hsproper
  have hspace : N.complex.space=convexHull ℝ (range b) := by
    rw [N.carrier_eq,referenceOpen_closure]
    exact (R.mesh.refSimplex host)
  obtain ⟨v,hv,hfv,hcard⟩ := simplex_filling_face_contained_full_face b N.complex
    N.finite_faces hspace hfN
  let v' : simplicialTopCells N.complex := ⟨v,hv,hcard⟩
  obtain ⟨t,ht⟩ := inserted_face_of_subset R host N v' f hfv
  refine ⟨insertedIndex R host N v',t,?_,?_⟩
  · simpa only [inserted_cell] using insertedCell_subset R host N v'
  · rw [inserted_physicalFace,ht]
    simp only [f,b,Finset.coe_image,MappedMesh.physicalFace,MappedMesh.referenceFace,
      FixedChart.referenceBasis]
    rfl

theorem wholeOuterFacets (hd : 1≤d)
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex)
    (s : Finset (Fin (d+1))) (hs : s.card=d) :
    ∃ j t,((mesh R host N).T j).cell⊆(R.mesh.T host).cell ∧
      (mesh R host N).physicalFace j t=R.mesh.physicalFace host s := by
  apply wholeProperFaces R host N hboundary s
  · exact Finset.card_pos.mp (by omega)
  · intro he
    have hc := congrArg Finset.card he
    simp only [Finset.card_univ,Fintype.card_fin,hs] at hc
    omega

/-- Computational boundary fitting uses the actual original open set,
including an original host incident to its frontier. -/
theorem boundaryFitted
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    (mesh R host N).BoundaryFitted := by
  intro x hx
  obtain ⟨i,s,hxs,hsfront⟩ := R.boundaryFitted x hx
  by_cases he : i=host
  · subst i
    have hsne : s.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,physicalFace_empty] at hxs
      exact hxs
    have hsproper : s≠Finset.univ := by
      intro he
      rw [he,FixedChart.physicalFace_univ] at hsfront
      obtain ⟨y,hy⟩ := R.mesh.interiorsNonempty host
      have hyfront := hsfront (interior_subset hy)
      exact hyfront.2 (by simpa only [D.isOpen.interior_eq] using R.mesh.interiorsFit host hy)
    obtain ⟨j,t,hj,hface⟩ := wholeProperFaces R host N hboundary s hsne hsproper
    exact ⟨j,t,hface.symm ▸ hxs,hface.symm ▸ hsfront⟩
  · refine ⟨exteriorIndex R host N i he,s,?_,?_⟩
    · simpa only [exterior_physicalFace] using hxs
    · simpa only [exterior_physicalFace] using hsfront

theorem maximumUpper : (mesh R host N).maxDiameter≤R.mesh.maxDiameter := by
  obtain ⟨r,hr⟩ := (mesh R host N).diameterValues_finite.isCompact.exists_isGreatest
    (mesh R host N).diameterValues_nonempty
  obtain ⟨j,hj⟩ := hr.1
  change sSup (mesh R host N).diameterValues≤R.mesh.maxDiameter
  rw [hr.csSup_eq,← hj]
  exact (diam_mono (cell_subset_parent R host N j)
    (R.mesh.T (parent R host N j)).compactCell.isBounded).trans
    (FixedChart.cell_diameter_bounds R.mesh (parent R host N j)).2

theorem minimumUpper : (mesh R host N).minDiameter≤R.mesh.minDiameter := by
  obtain ⟨r,hr⟩ := R.mesh.diameterValues_finite.isCompact.exists_isLeast R.mesh.diameterValues_nonempty
  obtain ⟨i,hi⟩ := hr.1
  change _≤sInf R.mesh.diameterValues
  rw [hr.csInf_eq,← hi]
  by_cases he : i=host
  · subst i
    obtain ⟨r,⟨s,hs⟩⟩ := N.diameterValues_nonempty (referenceOpen_nonempty R.mesh host)
    have hm := (FixedChart.cell_diameter_bounds (mesh R host N) (insertedIndex R host N s)).1
    rw [inserted_cell] at hm
    exact hm.trans (diam_mono (insertedCell_subset R host N s)
      (R.mesh.T host).compactCell.isBounded)
  · simpa only [exterior_cell] using
      (FixedChart.cell_diameter_bounds (mesh R host N) (exteriorIndex R host N i he)).1

/-- The full actual minimum retains the old minimum term separately
from any later proved lower bound on the inserted host cells. -/
theorem minimumLower {a : ℝ}
    (ha : ∀ s : simplicialTopCells N.complex,a≤diam (insertedCell R host N s).cell) :
    min R.mesh.minDiameter a≤(mesh R host N).minDiameter := by
  obtain ⟨r,hr⟩ := (mesh R host N).diameterValues_finite.isCompact.exists_isLeast
    (mesh R host N).diameterValues_nonempty
  obtain ⟨j,hj⟩ := hr.1
  change min R.mesh.minDiameter a≤sInf (mesh R host N).diameterValues
  rw [hr.csInf_eq,← hj]
  rcases index_cases R host N j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · dsimp only
    rw [exterior_cell]
    exact (min_le_left _ _).trans (FixedChart.cell_diameter_bounds R.mesh i).1
  · dsimp only
    rw [inserted_cell]
    exact (min_le_right _ _).trans (ha s)

end Filling

/-- A genuine reference frontier point belongs to an entire original
codimension-one vertex face, not merely to some subdivided boundary. -/
theorem reference_frontier_mem_facet (M : MappedMesh D) (host : Fin M.n)
    {x : E d} (hx : x∈frontier (M.T host).refCell) :
    ∃ a : Fin (d+1),x∈M.referenceFace host (Finset.univ.erase a) := by
  let b := FixedChart.referenceBasis M host
  have hc : IsClosed (M.T host).refCell := (Host.chart_ref_compact (M.T host)).isClosed
  have hxP : x∈convexHull ℝ (range b) := by
    change x ∈ convexHull ℝ (range (M.vertices host))
    rw [← M.refSimplex host]
    exact hc.closure_eq ▸ hx.1
  have hcoords : ∀ j,0≤b.coord j x := by
    simpa only [b.convexHull_eq_nonneg_coord,mem_setOf_eq] using hxP
  have hnot : ¬∀i,0<b.coord i x := by
    intro hpos
    apply hx.2
    rw [M.refSimplex host]
    change x∈interior (convexHull ℝ (range b))
    rw [b.interior_convexHull]
    exact hpos
  obtain ⟨a,ha⟩ := not_forall.mp hnot
  have hzero : b.coord a x=0 := le_antisymm (le_of_not_gt ha) (hcoords a)
  refine ⟨a,?_⟩
  change x∈convexHull ℝ (b '' ((Finset.univ.erase a : Finset (Fin (d+1))) : Set (Fin (d+1))))
  apply (RitzMain.Geometry.OrderedRefinement.mem_vertex_face_iff b _ x).mpr
  refine ⟨hxP,?_⟩
  intro j hj
  have hja : j=a := by simpa only [Finset.mem_coe,Finset.mem_erase,Finset.mem_univ,and_true,not_not] using hj
  simpa only [hja] using hzero

theorem two_facets_common_vertex (hd : 2≤d) (a b : Fin (d+1)) :
    ∃ j : Fin (d+1),j≠a ∧ j≠b := by
  by_contra hn
  push_neg at hn
  have hsub : (Finset.univ : Finset (Fin (d+1)))⊆{a,b} := by
    intro j hj
    by_cases ha : j=a
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      exact Or.inl ha
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      exact Or.inr (hn j ha)
  have hc := Finset.card_le_card hsub
  have hp : ({a,b} : Finset (Fin (d+1))).card≤2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  omega

section Maximum
variable (R : FixedRealization D) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (referenceOpen R.mesh host))

/-- Two whole original boundary facets share an original vertex when
d≥2. This yields the factor two for an arbitrary nonlinear physical host. -/
theorem hostDiameter_le_twice_maximum (hd : 2≤d)
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    diam (R.mesh.T host).cell≤2*(mesh R host N).maxDiameter := by
  obtain ⟨x,hx,y,hy,hxy⟩ := CompactFrontier.exists_frontier_pair
    (R.mesh.T host).compactCell ((R.mesh.interiorsNonempty host).mono interior_subset)
    (FixedChart.cell_diameter_pos (by omega) R.mesh host)
  obtain ⟨xr,hxr,hFx⟩ := FixedChart.cell_frontier_subset R.mesh R.faceToFace R.boundaryFitted host hx
  obtain ⟨yr,hyr,hFy⟩ := FixedChart.cell_frontier_subset R.mesh R.faceToFace R.boundaryFitted host hy
  obtain ⟨a,ha⟩ := reference_frontier_mem_facet R.mesh host hxr
  obtain ⟨b,hb⟩ := reference_frontier_mem_facet R.mesh host hyr
  obtain ⟨j,hja,hjb⟩ := two_facets_common_vertex hd a b
  let z : E d := (R.mesh.T host).forward (R.mesh.vertices host j)
  have hcard (i : Fin (d+1)) : (Finset.univ.erase i : Finset (Fin (d+1))).card=d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨pa,sa,hpa,hfa⟩ := wholeOuterFacets R host N (by omega) hboundary _ (hcard a)
  obtain ⟨pb,sb,hpb,hfb⟩ := wholeOuterFacets R host N (by omega) hboundary _ (hcard b)
  have hxFace : x∈R.mesh.physicalFace host (Finset.univ.erase a) := ⟨xr,ha,hFx⟩
  have hyFace : y∈R.mesh.physicalFace host (Finset.univ.erase b) := ⟨yr,hb,hFy⟩
  have hzFace (i : Fin (d+1)) (hji : j≠i) : z∈R.mesh.physicalFace host (Finset.univ.erase i) := by
    refine ⟨R.mesh.vertices host j,?_,rfl⟩
    apply subset_convexHull
    exact ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩,rfl⟩
  have hxCell := physicalFace_subset (mesh R host N) pa sa (hfa.symm ▸ hxFace)
  have hzaCell := physicalFace_subset (mesh R host N) pa sa (hfa.symm ▸ hzFace a hja)
  have hyCell := physicalFace_subset (mesh R host N) pb sb (hfb.symm ▸ hyFace)
  have hzbCell := physicalFace_subset (mesh R host N) pb sb (hfb.symm ▸ hzFace b hjb)
  have hxz := (dist_le_diam_of_mem ((mesh R host N).T pa).compactCell.isBounded hxCell hzaCell).trans
    (FixedChart.cell_diameter_bounds (mesh R host N) pa).2
  have hzy := (dist_le_diam_of_mem ((mesh R host N).T pb).compactCell.isBounded hzbCell hyCell).trans
    (FixedChart.cell_diameter_bounds (mesh R host N) pb).2
  rw [← hxy]
  nlinarith [dist_triangle x z y]

theorem maximumLower (hd : 2≤d)
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    R.mesh.maxDiameter/2≤(mesh R host N).maxDiameter := by
  obtain ⟨r,hr⟩ := R.mesh.diameterValues_finite.isCompact.exists_isGreatest R.mesh.diameterValues_nonempty
  obtain ⟨i,hi⟩ := hr.1
  change sSup R.mesh.diameterValues/2≤_
  rw [hr.csSup_eq,← hi]
  by_cases he : i=host
  · subst i
    have hh := hostDiameter_le_twice_maximum R host N hd hboundary
    linarith
  · have hh : diam (R.mesh.T i).cell≤(mesh R host N).maxDiameter := by
      simpa only [exterior_cell] using
        (FixedChart.cell_diameter_bounds (mesh R host N) (exteriorIndex R host N i he)).2
    linarith [(diam_nonneg : 0≤diam (R.mesh.T i).cell)]

/-- All original geometric fields are constructed on the literal mixed
mesh. This is a geometric constructor only; no physical source or growth
certificate is supplied as a premise or inferred as a conclusion. -/
def oneHostReplacement (hd : 2≤d)
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    Public.OneHostReplacement R.mesh where
  host := host
  mesh := mesh R host N
  parent := parent R host N
  reference := reference R host N
  referenceInto := reference_into R host N
  unchanged := unchanged R host N
  everyExterior := everyExterior R host N
  noExtraExterior := noExtraExterior R host N
  wholeOuterFacets := wholeOuterFacets R host N (by omega) hboundary
  faceToFace := faceToFace R host N hboundary
  compatible := compatibleMaps R host N hboundary
  boundary := boundaryFitted R host N hboundary
  maximumUpper := maximumUpper R host N
  maximumLower := maximumLower R host N hd hboundary
  minimumUpper := minimumUpper R host N

/-- The same complete geometry also inhabits the original refinement
record; all reference-parent maps are literal identity restrictions. -/
def fixedRefinement
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    FixedRefinement R (mesh R host N) where
  parent := parent R host N
  reference := reference R host N
  referenceInto := reference_into R host N
  forwardIdentity := unchanged R host N
  faceToFace := faceToFace R host N hboundary
  compatible := compatibleMaps R host N hboundary
  boundaryFitted := boundaryFitted R host N hboundary

/-- Finite original closed-cell chart bounds restrict to every new
cell, including all boundary points. No common normalization is assumed. -/
def realization
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    FixedRealization D where
  mesh := mesh R host N
  faceToFace := faceToFace R host N hboundary
  compatible := compatibleMaps R host N hboundary
  boundaryFitted := boundaryFitted R host N hboundary
  chartBound j := R.chartBound (parent R host N j)
  chartBiLipschitz := by
    intro j
    rcases index_cases R host N j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
    · simpa only [exterior_cell,parent_exterior] using R.chartBiLipschitz i
    · simpa only [inserted_cell,parent_inserted,insertedCell] using
        Host.restrictCell_biLipschitz (R.mesh.T host) (simplicialTopCellHull N.complex s)
          (simplicialTopCellHull_isCompact _ _) (referenceCarrier_subset R host N s)
          (R.chartBiLipschitz host)

end Maximum
end RitzPk.Completion.Geometry.FixedHost
