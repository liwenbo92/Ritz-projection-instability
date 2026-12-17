import RitzPk.Completion.Geometry.FixedHostReplacementGeometry
import RitzPk.Completion.Core.AffineSimplexNormalization
import RitzPk.Completion.Geometry.HostAffineCoordinates
import RitzPk.Completion.Core.FullSpaceCertificate

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedHostNormalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set MeasureTheory Metric
open scoped Classical ENNReal Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)}

def canonicalBasis (d : ℕ) : AffineBasis (Fin (d+1)) ℝ (E d) :=
  AffineSimplexNormalization.referenceBasis d

section Filling
variable (R : FixedRealization D) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))

def insertedEquiv (s : simplicialTopCells N.complex) : E d≃ᵃ[ℝ]E d :=
  AffineSimplexNormalization.basisEquiv (canonicalBasis d) (physicalTopCellBasis N.complex s)

theorem insertedEquiv_hull (s : simplicialTopCells N.complex) :
    insertedEquiv R host N s '' affineBasisHull (canonicalBasis d)=
      simplicialTopCellHull N.complex s := by
  simpa only [insertedEquiv,affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using
    AffineSimplexNormalization.basisEquiv_image (canonicalBasis d) (physicalTopCellBasis N.complex s)

def insertedCell (s : simplicialTopCells N.complex) : MappedCell d :=
  Host.reparametrizeCell (FixedHost.insertedCell R host N s) (insertedEquiv R host N s)

theorem insertedCell_reference (s : simplicialTopCells N.complex) :
    (insertedCell R host N s).refCell=affineBasisHull (canonicalBasis d) := by
  change (insertedEquiv R host N s).symm '' simplicialTopCellHull N.complex s=_
  rw [← insertedEquiv_hull R host N s,image_image]
  simp only [AffineEquiv.symm_apply_apply,image_id']

def cell : FixedHost.Index R host N→MappedCell d
  | .inl i=>R.mesh.T i.val
  | .inr s=>insertedCell R host N s

def vertices : FixedHost.Index R host N→Fin (d+1)→E d
  | .inl i=>R.mesh.vertices i.val
  | .inr _=>canonicalBasis d

theorem cell_physical (a : FixedHost.Index R host N) :
    (cell R host N a).cell=(FixedHost.cell R host N a).cell := by
  cases a <;> rfl

def mesh : MappedMesh D where
  n := (FixedHost.mesh R host N).n
  nPos := (FixedHost.mesh R host N).nPos
  bounded := R.mesh.bounded
  T i := cell R host N ((FixedHost.enumeration R host N).symm i)
  vertices i := vertices R host N ((FixedHost.enumeration R host N).symm i)
  independent := by
    intro i
    cases he : (FixedHost.enumeration R host N).symm i with
    | inl a=>simpa only [he,vertices] using R.mesh.independent a.val
    | inr s=>simpa only [he,vertices] using (canonicalBasis d).ind
  refSimplex := by
    intro i
    cases he : (FixedHost.enumeration R host N).symm i with
    | inl a=>simpa only [he,cell,vertices] using R.mesh.refSimplex a.val
    | inr s=>simpa only [he,cell,vertices,affineBasisHull] using insertedCell_reference R host N s
  interiorsFit := by
    intro i
    simpa only [cell_physical] using! (FixedHost.mesh R host N).interiorsFit i
  interiorsNonempty := by
    intro i
    simpa only [cell_physical] using! (FixedHost.mesh R host N).interiorsNonempty i
  cover := by
    simpa only [cell_physical] using! (FixedHost.mesh R host N).cover
  aeDisjoint := by
    intro i j hij
    simpa only [cell_physical] using! (FixedHost.mesh R host N).aeDisjoint hij

@[simp] theorem mesh_cell (i : Fin (mesh R host N).n) :
    ((mesh R host N).T i).cell=((FixedHost.mesh R host N).T i).cell :=
  cell_physical R host N _

@[simp] theorem mesh_exterior (i : Fin R.mesh.n) (hi : i≠host) :
    (mesh R host N).T (FixedHost.exteriorIndex R host N i hi)=R.mesh.T i := by
  simp only [mesh,FixedHost.exteriorIndex,Equiv.symm_apply_apply,cell]

@[simp] theorem mesh_inserted (s : simplicialTopCells N.complex) :
    (mesh R host N).T (FixedHost.insertedIndex R host N s)=insertedCell R host N s := by
  simp only [mesh,FixedHost.insertedIndex,Equiv.symm_apply_apply,cell]

theorem extrema : (mesh R host N).minDiameter=(FixedHost.mesh R host N).minDiameter ∧
    (mesh R host N).maxDiameter=(FixedHost.mesh R host N).maxDiameter := by
  have he : (mesh R host N).diameterValues=(FixedHost.mesh R host N).diameterValues := by
    unfold MappedMesh.diameterValues
    congr 1
    funext i
    rw [mesh_cell]
  exact ⟨congrArg sInf he,congrArg sSup he⟩

theorem shape {κ : ℝ} (h : (FixedHost.mesh R host N).ShapeBound κ) :
    (mesh R host N).ShapeBound κ := by
  intro i
  simpa only [mesh_cell] using h i

def referenceEquiv (i : Fin (mesh R host N).n) : E d≃ᵃ[ℝ]E d :=
  match (FixedHost.enumeration R host N).symm i with
  | .inl _=>AffineEquiv.refl ℝ (E d)
  | .inr s=>insertedEquiv R host N s

@[simp] theorem referenceEquiv_exterior (i : Fin R.mesh.n) (hi : i≠host) :
    referenceEquiv R host N (FixedHost.exteriorIndex R host N i hi)=AffineEquiv.refl ℝ (E d) := by
  simp only [referenceEquiv,FixedHost.exteriorIndex,Equiv.symm_apply_apply]

@[simp] theorem referenceEquiv_inserted (s : simplicialTopCells N.complex) :
    referenceEquiv R host N (FixedHost.insertedIndex R host N s)=insertedEquiv R host N s := by
  simp only [referenceEquiv,FixedHost.insertedIndex,Equiv.symm_apply_apply]

theorem coordinates (i : Fin (mesh R host N).n) :
    BijOn (referenceEquiv R host N i) ((mesh R host N).T i).refCell
      ((FixedHost.mesh R host N).T i).refCell ∧
    EqOn ((mesh R host N).T i).forward
      (((FixedHost.mesh R host N).T i).forward ∘ referenceEquiv R host N i)
      ((mesh R host N).T i).refCell := by
  rcases FixedHost.index_cases R host N i with ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
  · simp only [mesh_exterior,FixedHost.exterior_cell,referenceEquiv_exterior]
    exact ⟨⟨fun _ hx=>hx,(AffineEquiv.refl ℝ (E d)).injective.injOn,
      fun x hx=>⟨x,hx,rfl⟩⟩,fun _ _=>rfl⟩
  · simpa only [mesh_inserted,FixedHost.inserted_cell,referenceEquiv_inserted,insertedCell] using
      Host.reparametrizeCell_parent (FixedHost.insertedCell R host N s) (insertedEquiv R host N s)

theorem face_image (i : Fin (mesh R host N).n) (s : Finset (Fin (d+1))) :
    referenceEquiv R host N i '' (mesh R host N).referenceFace i s=
      (FixedHost.mesh R host N).referenceFace i s := by
  rcases FixedHost.index_cases R host N i with ⟨a,ha,rfl⟩ | ⟨t,rfl⟩
  · rw [referenceEquiv_exterior]
    simp [MappedMesh.referenceFace,mesh,FixedHost.mesh,
      FixedHost.exteriorIndex,vertices,FixedHost.vertices]
  · rw [referenceEquiv_inserted,FixedHost.inserted_referenceFace]
    simp only [MappedMesh.referenceFace,mesh,FixedHost.insertedIndex,Equiv.symm_apply_apply,vertices]
    change (insertedEquiv R host N t).toAffineMap ''
      convexHull ℝ (canonicalBasis d '' (s:Set (Fin (d+1))))=_
    rw [(insertedEquiv R host N t).toAffineMap.image_convexHull,image_image]
    congr 1
    congr 1
    exact funext (AffineSimplexNormalization.basisEquiv_vertex _ _)

theorem face_bijOn (i : Fin (mesh R host N).n) (s : Finset (Fin (d+1))) :
    BijOn (referenceEquiv R host N i) ((mesh R host N).referenceFace i s)
      ((FixedHost.mesh R host N).referenceFace i s) := by
  have he := face_image R host N i s
  refine ⟨?_,(referenceEquiv R host N i).injective.injOn,?_⟩
  · intro x hx
    rw [← he]
    exact mem_image_of_mem _ hx
  · intro x hx
    rwa [← he] at hx

theorem physicalFace (i : Fin (mesh R host N).n) (s : Finset (Fin (d+1))) :
    (mesh R host N).physicalFace i s=(FixedHost.mesh R host N).physicalFace i s := by
  rw [MappedMesh.physicalFace,MappedMesh.physicalFace,← face_image R host N i s,image_image]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,((coordinates R host N i).2
      (FixedChart.referenceFace_subset (mesh R host N) i s hx)).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(coordinates R host N i).2
      (FixedChart.referenceFace_subset (mesh R host N) i s hx)⟩

theorem faceToFace (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    (mesh R host N).FaceToFace := by
  intro i j hij
  obtain ⟨s,t,hs,ht⟩ := FixedHost.faceToFace R host N hboundary i j hij
  exact ⟨s,t,by simpa only [mesh_cell,physicalFace] using hs,
    by simpa only [mesh_cell,physicalFace] using ht⟩

theorem compatible (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    (mesh R host N).CompatibleMaps := by
  intro i j hij s t hs ht
  have hs' := hs
  have ht' := ht
  simp only [physicalFace,mesh_cell] at hs' ht'
  obtain ⟨B,hB,hmap⟩ := FixedHost.compatibleMaps R host N hboundary i j hij s t hs' ht'
  let A := referenceEquiv R host N i
  let C := referenceEquiv R host N j
  let e := C.symm.toAffineMap.comp (B.comp A.toAffineMap)
  have hA := face_bijOn R host N i s
  have hC := face_bijOn R host N j t
  have hCback : MapsTo C.symm ((FixedHost.mesh R host N).referenceFace j t)
      ((mesh R host N).referenceFace j t) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hC.surjOn hx
    simpa only [C,AffineEquiv.symm_apply_apply] using hy
  refine ⟨e,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    exact hCback (hB.mapsTo (hA.mapsTo hx))
  · intro x hx y hy hxy
    apply A.injective
    apply hB.injOn (hA.mapsTo hx) (hA.mapsTo hy)
    exact C.symm.injective hxy
  · intro y hy
    obtain ⟨z,hz,hzy⟩ := hB.surjOn (hC.mapsTo hy)
    obtain ⟨x,hx,hxz⟩ := hA.surjOn hz
    exact ⟨x,hx,by change C.symm (B (A x))=y; rw [hxz,hzy,C.symm_apply_apply]⟩
  · intro x hx
    have he : e x∈(mesh R host N).referenceFace j t := hCback (hB.mapsTo (hA.mapsTo hx))
    change ((mesh R host N).T j).forward (e x)=((mesh R host N).T i).forward x
    rw [(coordinates R host N j).2 (FixedChart.referenceFace_subset _ _ _ he),
      (coordinates R host N i).2 (FixedChart.referenceFace_subset _ _ _ hx)]
    change ((FixedHost.mesh R host N).T j).forward (C (C.symm (B (A x))))=_
    rw [C.apply_symm_apply]
    exact hmap (hA.mapsTo hx)

theorem boundary (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    (mesh R host N).BoundaryFitted := by
  intro x hx
  obtain ⟨i,s,hxi,hs⟩ := FixedHost.boundaryFitted R host N hboundary x hx
  exact ⟨i,s,by simpa only [physicalFace] using hxi,by simpa only [physicalFace] using hs⟩

/-- The original one-host contract is retained literally, including
exterior records and whole original physical boundary facets. -/
def replacement (hd : 2≤d)
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    Public.OneHostReplacement R.mesh where
  host := host
  mesh := mesh R host N
  parent := FixedHost.parent R host N
  reference i := (referenceEquiv R host N i).toAffineMap
  referenceInto := by
    intro i x hx
    exact FixedHost.reference_into R host N i ((coordinates R host N i).1.mapsTo hx)
  unchanged := by
    intro i x hx
    exact ((coordinates R host N i).2 hx).trans
      (FixedHost.unchanged R host N i ((coordinates R host N i).1.mapsTo hx))
  everyExterior := fun i hi=>⟨FixedHost.exteriorIndex R host N i hi,mesh_exterior R host N i hi⟩
  noExtraExterior := by
    intro i hi
    rcases FixedHost.index_cases R host N i with ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
    · simpa only [FixedHost.parent_exterior] using mesh_exterior R host N a ha
    · exact (hi (FixedHost.parent_inserted R host N s)).elim
  wholeOuterFacets := by
    intro s hs
    obtain ⟨i,t,hsub,he⟩ := FixedHost.wholeOuterFacets R host N (by omega) hboundary s hs
    exact ⟨i,t,by simpa only [mesh_cell] using hsub,by simpa only [physicalFace] using he⟩
  faceToFace := faceToFace R host N hboundary
  compatible := compatible R host N hboundary
  boundary := boundary R host N hboundary
  maximumUpper := (extrema R host N).2.symm ▸ FixedHost.maximumUpper R host N
  maximumLower := (extrema R host N).2.symm ▸ FixedHost.maximumLower R host N hd hboundary
  minimumUpper := (extrema R host N).1.symm ▸ FixedHost.minimumUpper R host N

def subdivision (k : ℕ) : MappedSubdivision (fun _=>k) (FixedHost.mesh R host N).T
    (fun _=>k) (mesh R host N).T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ id
    (fun i=>(referenceEquiv R host N i).toAffineMap)
    (fun i=>(coordinates R host N i).1.mapsTo) (fun i=>(coordinates R host N i).2)
    (fun _=>le_rfl)

def reverseSubdivision (k : ℕ) : MappedSubdivision (fun _=>k) (mesh R host N).T
    (fun _=>k) (FixedHost.mesh R host N).T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ id
    (fun i=>(referenceEquiv R host N i).symm.toAffineMap)
    (by
      intro i x hx
      obtain ⟨y,hy,rfl⟩ := (coordinates R host N i).1.surjOn hx
      erw [(referenceEquiv R host N i).symm_apply_apply y]
      exact hy)
    (by
      intro i x hx
      obtain ⟨y,hy,rfl⟩ := (coordinates R host N i).1.surjOn hx
      dsimp only [id,Function.comp_apply]
      erw [(referenceEquiv R host N i).symm_apply_apply y]
      exact
        ((coordinates R host N i).2 hy).symm)
    (fun _=>le_rfl)

theorem fullSpace_eq (k : ℕ) :
    ((mesh R host N).pkStage k).V=((FixedHost.mesh R host N).pkStage k).V :=
  le_antisymm ((reverseSubdivision R host N k).fullSpace_le D)
    ((subdivision R host N k).fullSpace_le D)

/-- The actual physical input and dual are retained, as H01 elements.
The all-probe bound uses equality of the entire physical Pk spaces. -/
def certificate {K : Set (E d)} {s C : ℝ}
    (Z : SignedStageCertificate ((FixedHost.mesh R host N).pkStage k) K s C) :
    SignedStageCertificate ((mesh R host N).pkStage k) K s C :=
  SignedStageCertificate.transferCertificate (fullSpace_eq R host N k) Z

@[simp] theorem certificate_input {K : Set (E d)} {s C : ℝ}
    (Z : SignedStageCertificate ((FixedHost.mesh R host N).pkStage k) K s C) :
    (certificate R host N Z).input=Z.input :=
  SignedStageCertificate.transferCertificate_input (fullSpace_eq R host N k) Z

end Filling
end RitzPk.Completion.Geometry.FixedHostNormalized
