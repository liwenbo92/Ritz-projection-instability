import RitzPk.Completion.Geometry.HostOpenGeometry
import RitzPk.Completion.Geometry.FixedChartBounds
import RitzPk.Geometry.CanonicalDualSobolev
import RitzMain.Realization.PhysicalNodalGluing

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set MeasureTheory
open scoped Classical Topology

variable {d : ℕ}

def normalizedReferenceBasis (H : NormalizedHost d) :
    AffineBasis (Fin (d+1)) ℝ (E d) :=
  ⟨H.refVertices,H.refIndependent,
    H.refIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩

theorem normalized_reference_nonempty (H : NormalizedHost d)
    (hQ : (H.refDomain : Set (E d))=interior H.chart.refCell) :
    (H.refDomain : Set (E d)).Nonempty := by
  rw [hQ,H.refSimplex]
  exact affineBasisHull_interior_nonempty (normalizedReferenceBasis H)

local instance topFintype {D : TopologicalSpace.Opens (E d)} (R : BoundaryFittedMesh D) :
    Fintype (simplicialTopCells R.complex) :=
  (simplicialTopCells_finite R.complex R.finite_faces).fintype

def subdivisionEnumeration {D : TopologicalSpace.Opens (E d)} (R : BoundaryFittedMesh D) :
    Fin (Fintype.card (simplicialTopCells R.complex)) ≃
    simplicialTopCells R.complex := (Fintype.equivFin _).symm

section Mesh
variable (H : NormalizedHost d) (R : BoundaryFittedMesh H.refDomain)

theorem subdivisionCarrier_subset (s : simplicialTopCells R.complex) :
    simplicialTopCellHull R.complex s ⊆ H.chart.refCell := by
  rw [H.refEq,← R.carrier_eq]
  exact R.complex.convexHull_subset_space s.property.1

def subdivisionCell (s : simplicialTopCells R.complex) : MappedCell d :=
  restrictCell H.chart (simplicialTopCellHull R.complex s)
    (simplicialTopCellHull_isCompact _ _) (subdivisionCarrier_subset H R s)

theorem subdivisionCell_cover :
    closure (H.U : Set (E d)) = ⋃ s : simplicialTopCells R.complex,
      (subdivisionCell H R s).cell := by
  rw [← H.physEq,← chart_forward_image H.chart]
  have hr : H.chart.refCell = ⋃ s : simplicialTopCells R.complex,
      simplicialTopCellHull R.complex s :=
    H.refEq.trans (boundaryFittedTopCellUnion_eq_closure R).symm
  rw [hr,Set.image_iUnion]
  rfl

variable
  (hQ : (H.refDomain : Set (E d))=interior H.chart.refCell)
  (hU : (H.U : Set (E d))=interior H.chart.cell)
  (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))

/-- The finite mesh uses literal restrictions of the same global maps;
only the complete reference and physical carrier sets are subdivided. -/
def subdivisionMesh : MappedMesh H.U where
  n := Fintype.card (simplicialTopCells R.complex)
  nPos := by
    apply Fintype.card_pos_iff.mpr
    obtain ⟨x,hx⟩ := normalized_reference_nonempty H hQ
    obtain ⟨s,_⟩ := mem_iUnion.mp
      (simplicialTopCellHull_cover H.refDomain R.complex R.finite_faces R.carrier_eq hx)
    exact ⟨s⟩
  bounded := H.chart.compactCell.isBounded.subset (by
    rw [H.physEq]
    exact subset_closure)
  T i := subdivisionCell H R (subdivisionEnumeration R i)
  vertices i := physicalTopCellBasis R.complex (subdivisionEnumeration R i)
  independent := fun _ => (physicalTopCellBasis _ _).ind
  refSimplex := by
    intro i
    simp only [subdivisionCell,restrictCell,range_physicalTopCellBasis,simplicialTopCellHull]
  interiorsFit := by
    intro i
    rw [hU]
    apply interior_mono
    rintro _ ⟨x,hx,rfl⟩
    exact H.chart.mapsForward (subdivisionCarrier_subset H R _ hx)
  interiorsNonempty := by
    intro i
    apply image_interior_nonempty H.chart hF (subdivisionCarrier_subset H R _)
    simpa only [affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using
      affineBasisHull_interior_nonempty (physicalTopCellBasis R.complex (subdivisionEnumeration R i))
  cover := by
    rw [subdivisionCell_cover H R]
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨(subdivisionEnumeration R).symm s,by simpa using hs⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨subdivisionEnumeration R i,hi⟩
  aeDisjoint := by
    intro i j hij
    apply chart_images_aeDisjoint H.chart ⟨H.Lpos,H.biLip⟩
      (subdivisionCarrier_subset H R _) (subdivisionCarrier_subset H R _)
    exact boundaryFittedTopCells_aeDisjoint R
      (fun he => hij ((subdivisionEnumeration R).injective he))

theorem subdivision_referenceFace_subset (i : Fin (subdivisionMesh H R hQ hU hF).n)
    (s : Finset (Fin (d+1))) :
    (subdivisionMesh H R hQ hU hF).referenceFace i s ⊆ H.chart.refCell := by
  apply Set.Subset.trans _ (subdivisionCarrier_subset H R (subdivisionEnumeration R i))
  change convexHull ℝ (physicalTopCellBasis R.complex (subdivisionEnumeration R i) ''
    (s : Set (Fin (d+1)))) ⊆ convexHull ℝ ((subdivisionEnumeration R i).val : Set (E d))
  rw [← range_physicalTopCellBasis R.complex (subdivisionEnumeration R i)]
  apply convexHull_mono
  rintro _ ⟨j,hj,rfl⟩
  exact mem_range_self j

theorem subdivision_face_of_subset (s : simplicialTopCells R.complex)
    (f : Finset (E d)) (hf : f⊆s.val) :
    ∃ t : Finset (Fin (d+1)),
      (subdivisionMesh H R hQ hU hF).referenceFace
        ((subdivisionEnumeration R).symm s) t=convexHull ℝ (f : Set (E d)) := by
  let t : Finset (Fin (d+1)) := Finset.univ.filter (fun j => physicalTopCellBasis R.complex s j ∈ f)
  refine ⟨t,?_⟩
  change convexHull ℝ (physicalTopCellBasis R.complex
    (subdivisionEnumeration R ((subdivisionEnumeration R).symm s)) '' (t : Set (Fin (d+1)))) = _
  rw [(subdivisionEnumeration R).apply_symm_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (Finset.mem_filter.mp hj).2
  · intro hx
    have hxs : x ∈ range (physicalTopCellBasis R.complex s) := by
      rw [range_physicalTopCellBasis]
      exact hf hx
    obtain ⟨j,rfl⟩ := hxs
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hx⟩,rfl⟩

theorem subdivision_faceToFace : (subdivisionMesh H R hQ hU hF).FaceToFace := by
  intro i j hij
  let s := subdivisionEnumeration R i
  let t := subdivisionEnumeration R j
  let f : Finset (E d) := s.val ∩ t.val
  obtain ⟨a,ha⟩ := subdivision_face_of_subset H R hQ hU hF s f Finset.inter_subset_left
  obtain ⟨b,hb⟩ := subdivision_face_of_subset H R hQ hU hF t f Finset.inter_subset_right
  have ha' : (subdivisionMesh H R hQ hU hF).referenceFace i a=convexHull ℝ (f : Set (E d)) := by
    simpa only [s,Equiv.symm_apply_apply] using ha
  have hb' : (subdivisionMesh H R hQ hU hF).referenceFace j b=convexHull ℝ (f : Set (E d)) := by
    simpa only [t,Equiv.symm_apply_apply] using hb
  have hh : simplicialTopCellHull R.complex s ∩ simplicialTopCellHull R.complex t=
      convexHull ℝ (f : Set (E d)) := by
    simpa only [simplicialTopCellHull,f,Finset.coe_inter] using
      R.complex.convexHull_inter_convexHull s.property.1 t.property.1
  have he : ((subdivisionMesh H R hQ hU hF).T i).cell ∩
      ((subdivisionMesh H R hQ hU hF).T j).cell=
      H.chart.forward '' convexHull ℝ (f : Set (E d)) := by
    change (H.chart.forward '' simplicialTopCellHull R.complex s) ∩
      (H.chart.forward '' simplicialTopCellHull R.complex t) = _
    rw [← chart_image_inter H.chart (subdivisionCarrier_subset H R s)
      (subdivisionCarrier_subset H R t),hh]
  refine ⟨a,b,?_,?_⟩
  · change _=H.chart.forward '' (subdivisionMesh H R hQ hU hF).referenceFace i a
    rw [ha']
    exact he
  · change _=H.chart.forward '' (subdivisionMesh H R hQ hU hF).referenceFace j b
    rw [hb']
    exact he

/-- Every pair of representing faces is handled, even when the face
sets have different vertex enumerations in their two full simplices. -/
theorem subdivision_compatible : (subdivisionMesh H R hQ hU hF).CompatibleMaps := by
  intro i j hij s t hs ht
  have href : (subdivisionMesh H R hQ hU hF).referenceFace i s=
      (subdivisionMesh H R hQ hU hF).referenceFace j t :=
    chart_image_eq_of_image_eq H.chart
      (subdivision_referenceFace_subset H R hQ hU hF i s)
      (subdivision_referenceFace_subset H R hQ hU hF j t) (hs.trans ht.symm)
  refine ⟨AffineMap.id ℝ (E d),?_,fun _ _ => rfl⟩
  exact ⟨fun _ hx => href ▸ hx,fun _ _ _ _ he => he,
    fun x hx => ⟨x,href.symm ▸ hx,rfl⟩⟩

variable (hG : MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell))

include hQ hU hG in
theorem normalized_forward_frontier :
    MapsTo H.chart.forward (frontier (H.refDomain : Set (E d)))
      (frontier (H.U : Set (E d))) := by
  intro x hx
  have hxr : x ∈ H.chart.refCell := by rw [H.refEq]; exact frontier_subset_closure hx
  rw [frontier,H.U.isOpen.interior_eq]
  refine ⟨?_,?_⟩
  · rw [← H.physEq]
    exact H.chart.mapsForward hxr
  · intro hxu
    have hp := hG (hU ▸ hxu)
    rw [H.chart.leftInverse hxr,← hQ] at hp
    exact hx.2 (H.refDomain.isOpen.interior_eq.symm ▸ hp)

include hQ hU hF in
theorem normalized_inverse_frontier :
    MapsTo H.chart.inverse (frontier (H.U : Set (E d)))
      (frontier (H.refDomain : Set (E d))) := by
  intro x hx
  have hxc : x ∈ H.chart.cell := by rw [H.physEq]; exact frontier_subset_closure hx
  rw [frontier,H.refDomain.isOpen.interior_eq]
  refine ⟨?_,?_⟩
  · rw [← H.refEq]
    exact H.chart.mapsInverse hxc
  · intro hxr
    have hp := hF (hQ ▸ hxr)
    rw [H.chart.rightInverse hxc,← hU] at hp
    exact hx.2 (H.U.isOpen.interior_eq.symm ▸ hp)

include hG in
theorem subdivision_boundaryFitted : (subdivisionMesh H R hQ hU hF).BoundaryFitted := by
  intro x hx
  have hxc : x ∈ H.chart.cell := by rw [H.physEq]; exact frontier_subset_closure hx
  obtain ⟨f,hf,hxf,hfront⟩ := R.boundary_fit (H.chart.inverse x)
    (normalized_inverse_frontier H hQ hU hF hx)
  obtain ⟨v,hv,hfv,hcard⟩ := finite_complex_face_contained_full_face_of_open_closure
    R.complex R.finite_faces (H.refDomain : Set (E d)) H.refDomain.isOpen R.carrier_eq hf
  let v' : simplicialTopCells R.complex := ⟨v,hv,by simpa only [E,finrank_euclideanSpace_fin] using hcard⟩
  obtain ⟨t,ht⟩ := subdivision_face_of_subset H R hQ hU hF v' f hfv
  refine ⟨(subdivisionEnumeration R).symm v',t,?_,?_⟩
  · change x ∈ H.chart.forward '' (subdivisionMesh H R hQ hU hF).referenceFace _ _
    rw [ht]
    exact ⟨H.chart.inverse x,hxf,H.chart.rightInverse hxc⟩
  · change H.chart.forward '' (subdivisionMesh H R hQ hU hF).referenceFace _ _ ⊆ _
    rw [ht]
    rintro _ ⟨y,hy,rfl⟩
    exact normalized_forward_frontier H hQ hU hG (hfront hy)

def subdivisionFixedRealization : FixedRealization H.U where
  mesh := subdivisionMesh H R hQ hU hF
  faceToFace := subdivision_faceToFace H R hQ hU hF
  compatible := subdivision_compatible H R hQ hU hF
  boundaryFitted := subdivision_boundaryFitted H R hQ hU hF hG
  chartBound := fun _ => H.L
  chartBiLipschitz := fun i =>
    restrictCell_biLipschitz H.chart _ (simplicialTopCellHull_isCompact _ (subdivisionEnumeration R i)) (subdivisionCarrier_subset H R (subdivisionEnumeration R i)) ⟨H.Lpos,H.biLip⟩

include hG in
theorem subdivision_shape (hd : 0 < d) {κ : ℝ} (hκ : R.ShapeBound κ) :
    (subdivisionMesh H R hQ hU hF).ShapeBound (2*H.L^2*κ) := by
  intro i
  let s := subdivisionEnumeration R i
  let T := (subdivisionMesh H R hQ hU hF).T i
  have hc : IsCompact T.refCell := simplicialTopCellHull_isCompact R.complex s
  have hne : T.refCell.Nonempty := by
    change (simplicialTopCellHull R.complex s).Nonempty
    simpa only [affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using
      (affineBasisHull_interior_nonempty (physicalTopCellBasis R.complex s)).mono interior_subset
  have hs := FixedChart.image_shape_bound hd
    (subdivisionFixedRealization H R hQ hU hF hG) i (Set.Subset.refl T.refCell) hc hne
    (hκ s).1 (hκ s).2
  simpa only [chart_forward_image,subdivisionFixedRealization] using! hs

/-- Every original geometric field is produced. The trace premise is
the literal reference boundary equation supplied by a chosen filling. -/
def unchangedSubdivision
    (htrace : traceFaceSets R (frontier (H.refDomain : Set (E d)))=
      traceFaceSets H.referenceMesh (frontier (H.refDomain : Set (E d)))) :
    UnchangedHostSubdivision H where
  refMesh := R
  mapped := subdivisionMesh H R hQ hU hF
  boundarySame := htrace
  referenceCell := subdivisionEnumeration R
  subChart := by
    intro i
    refine ⟨AffineMap.id ℝ (E d),?_,fun _ _ => rfl⟩
    exact ⟨fun _ hx => hx,fun _ _ _ _ he => he,fun x hx => ⟨x,hx,rfl⟩⟩
  faceToFace := subdivision_faceToFace H R hQ hU hF
  mapsMatch := subdivision_compatible H R hQ hU hF
  boundaryFit := subdivision_boundaryFitted H R hQ hU hF hG

end Mesh
end RitzPk.Completion.Geometry.Host
