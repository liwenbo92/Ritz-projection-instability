import RitzPk.Completion.HighDim.PacketPhysicalMeshes

/-!
# Actual physical frame, complete cap and enclosing collar assembly

The actual packet parent and children are unchanged.  One matched source
complex supplies the original cap, the pre-shear frame and the complete
collar.  Only the frame mesh receives the already constructed facet shear;
its whole root and child boundaries are fixed.  Thus complete trace-face
sets agree with the original cap, without shearing its overlapping
interior.  The output is a real `PhysicalFrameGeometry` with all fields.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.PacketPacking
open scoped Classical

/-- An injective affine self-map in finite dimension is an affine
equivalence; no bijectivity or image-field data is an extra premise. -/
def affineEquivOfInjective {d : ℕ} (a : E d →ᵃ[ℝ] E d)
    (ha : Function.Injective a) : E d ≃ᵃ[ℝ] E d := by
  have hl : Function.Injective a.linear := a.linear_injective_iff.mpr ha
  have hsur : Function.Surjective a.linear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hl
  apply AffineEquiv.ofBijective (φ := a)
  refine ⟨ha,?_⟩
  intro y
  obtain ⟨x,hx⟩ := hsur (y-a 0)
  refine ⟨x,?_⟩
  have h := a.map_vadd (0 : E d) x
  simpa only [vadd_eq_add,add_zero,hx,sub_add_cancel] using h

theorem faceAffine_top_equivalences {d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (E d)) (F : E d → E d)
    (hF : IsFaceAffine K F) (s : simplicialTopCells K) :
    ∃ a : E d ≃ᵃ[ℝ] E d, EqOn F a (simplicialTopCellHull K s) := by
  obtain ⟨a,hai,ha⟩ := hF s.val s.property.1
  exact ⟨affineEquivOfInjective a hai,ha⟩

/-- A full fixed boundary has exactly the same trace hulls after the
actual frame deformation, including all lower-dimensional contacts. -/
theorem traceFaceSets_imageOn_fixed {d : ℕ} {D : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ a : E d ≃ᵃ[ℝ] E d,
      EqOn F a (simplicialTopCellHull M.complex s))
    (U : TopologicalSpace.Opens (E d)) (hU : F '' (D : Set (E d))=(U : Set (E d)))
    (B : Set (E d)) (hfix : EqOn F id B) :
    traceFaceSets (RitzPk.Completion.piecewiseAffineMeshImageOn M F hA U hU) B=
      traceFaceSets M B := by
  have hB : F '' B=B := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩; simpa only [hfix hx,id_eq] using hx
    · intro x hx; exact ⟨x,hx,hfix hx⟩
  have htrace := RitzPk.Completion.traceFaceSets_piecewiseAffineMeshImage M F hA B
  rw [hB] at htrace
  change traceFaceSets (RitzPk.Completion.piecewiseAffineMeshImage M F hA) B=_
  rw [htrace]
  ext S
  constructor
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨s,hs,hS,hSB⟩ := hA
    have himage : F '' A=A := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x,hx,rfl⟩; simpa only [hfix (hSB hx),id_eq] using hx
      · intro x hx; exact ⟨x,hx,hfix (hSB hx)⟩
    change F '' A ∈ traceFaceSets M B
    rw [himage]
    exact ⟨s,hs,hS,hSB⟩
  · intro hS
    refine ⟨S,hS,?_⟩
    obtain ⟨s,hs,hS,hSB⟩ := hS
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩; simpa only [hfix (hSB hx),id_eq] using hx
    · intro x hx; exact ⟨x,hx,hfix (hSB hx)⟩

namespace PacketGeometry
variable {n k : ℕ} {p : PacketParameters (n+2) k} (G : PacketGeometry p)

theorem parent_join_image :
    (coordHomeomorph n).symm '' rootOpen n p.M=(G.parent : Set (E (n+2))) := by
  rw [← G.parent_split_image]
  simp only [Set.image_image,(coordHomeomorph n).symm_apply_apply]
  exact Set.image_id _

theorem frame_join_image : (coordHomeomorph n).symm ''
    packetFrameProduct p.packing_dimension p.packing_large=(G.frame : Set (E (n+2))) := by
  rw [← G.frame_split_image]
  simp only [Set.image_image,(coordHomeomorph n).symm_apply_apply]
  exact Set.image_id _

theorem root_frontier_join : (coordHomeomorph n).symm '' frontier (rootOpen n p.M)=
    frontier (G.parent : Set (E (n+2))) := by
  rw [(coordHomeomorph n).symm.image_frontier,G.parent_join_image]

theorem child_frontier_join (i : Fin p.childCount) : (coordHomeomorph n).symm ''
    (childProduct p.packing_dimension p.packing_large (p.packingChildEquiv i) ''
      frontier (rootOpen n p.M))=
    (G.child i).apply '' frontier (G.parent : Set (E (n+2))) := by
  rw [← G.child_frontier_split_image]
  simp only [Set.image_image,(coordHomeomorph n).symm_apply_apply]

theorem child_join (i : Fin p.childCount) (z : Ambient n) :
    (coordHomeomorph n).symm
      (childProduct p.packing_dimension p.packing_large (p.packingChildEquiv i) z)=
      (G.child i).apply ((coordHomeomorph n).symm z) := by
  apply (coordHomeomorph n).injective
  rw [(coordHomeomorph n).apply_symm_apply,G.child_split_apply,
    (coordHomeomorph n).apply_symm_apply]

end PacketGeometry

namespace PreparedPacketShear
variable {n k : ℕ} {p : PacketParameters (n+2) k} {G : PacketGeometry p}
  (S : PreparedPacketShear G) (C : CompletedPacketCollar S.mesh)

def capMesh : BoundaryFittedMesh G.parent :=
  fittedMeshOnEqualOpen
    (sourceFittedMesh (rootOpen_isOpen n p.M) S.mesh.cap S.mesh.root
      S.mesh.cap_finite S.mesh.cap_space (rootOpen_regularOpen n p.M)
      (le_of_restrictComplex_eq S.mesh.cap S.mesh.root _ S.mesh.cap_root) S.mesh.root_space)
    G.parent G.parent_join_image

def sourceFrameMesh : BoundaryFittedMesh G.frame :=
  fittedMeshOnEqualOpen
    (sourceFittedMesh (packetFrameProduct_isOpen p.packing_dimension p.packing_large)
      S.mesh.frame S.mesh.trueBoundary S.mesh.frame_finite S.mesh.frame_space
      (packetFrameProduct_regularOpen p.packing_dimension p.packing_large)
      S.mesh.trueBoundary_le S.mesh.trueBoundary_space)
    G.frame G.frame_join_image

def outer : TopologicalSpace.Opens (E (n+2)) :=
  sourceOpen (interior (convexHull ℝ (range C.enclosure.basis))) isOpen_interior

def collar : TopologicalSpace.Opens (E (n+2)) :=
  sourceOpen (packetCompleteCollar C.enclosure.basis p.M)
    (packetCompleteCollar_open C.enclosure.basis p.M)

theorem collar_boundary_disjoint : Disjoint S.mesh.root.space
    (simplexBoundaryComplex C.enclosure.basis).space := by
  rw [S.mesh.root_space,simplexBoundaryComplex_space]
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hy.2 (C.enclosure.parent_inside_outer (frontier_subset_closure hx))

def collarBoundary : _root_.Geometry.SimplicialComplex ℝ (Ambient n) :=
  disjointUnionComplex S.mesh.root (simplexBoundaryComplex C.enclosure.basis)
    (S.collar_boundary_disjoint C)

theorem collarBoundary_space : (S.collarBoundary C).space=
    frontier (packetCompleteCollar C.enclosure.basis p.M) := by
  rw [collarBoundary,disjointUnionComplex_space,S.mesh.root_space,simplexBoundaryComplex_space,
    C.enclosure.completeCollar_frontier]

theorem collarBoundary_le : S.collarBoundary C ≤ C.complex := by
  intro s hs
  rcases hs with hs|hs
  · exact le_of_restrictComplex_eq C.complex S.mesh.root _ C.rootRestriction hs
  · exact le_of_restrictComplex_eq C.complex (simplexBoundaryComplex C.enclosure.basis)
      _ C.outerRestriction hs

def collarMesh : BoundaryFittedMesh (S.collar C) :=
  sourceFittedMesh (packetCompleteCollar_open C.enclosure.basis p.M)
    C.complex (S.collarBoundary C) C.finite C.space C.enclosure.completeCollar_regularOpen
    (S.collarBoundary_le C) (S.collarBoundary_space C)

theorem source_root_match : traceFaceSets S.sourceFrameMesh
    (frontier (G.parent : Set (E (n+2))))=
    traceFaceSets S.capMesh (frontier (G.parent : Set (E (n+2)))) := by
  rw [← G.root_frontier_join,physicalTraceHulls_eq S.sourceFrameMesh S.mesh.frame rfl,
    physicalTraceHulls_eq S.capMesh S.mesh.cap rfl]
  exact congrArg (fun B => (fun A => (coordHomeomorph n).symm '' A) '' B)
    (complexTraceHulls_eq_of_restriction S.mesh.frame S.mesh.cap _
      (S.mesh.frame_root.trans S.mesh.cap_root.symm))

theorem collar_root_match : traceFaceSets (S.collarMesh C)
    (frontier (G.parent : Set (E (n+2))))=
    traceFaceSets S.capMesh (frontier (G.parent : Set (E (n+2)))) := by
  rw [← G.root_frontier_join,physicalTraceHulls_eq (S.collarMesh C) C.complex rfl,
    physicalTraceHulls_eq S.capMesh S.mesh.cap rfl]
  exact congrArg (fun B => (fun A => (coordHomeomorph n).symm '' A) '' B)
    (complexTraceHulls_eq_of_restriction C.complex S.mesh.cap _
      (C.rootRestriction.trans S.mesh.cap_root.symm))

theorem source_child_match (i : Fin p.childCount) :
    traceFaceSets S.sourceFrameMesh ((G.child i).apply '' frontier (G.parent : Set (E (n+2))))=
      (fun A => (G.child i).apply '' A) ''
        traceFaceSets S.capMesh (frontier (G.parent : Set (E (n+2)))) := by
  let j := p.packingChildEquiv i
  let f := childProductAffine p.packing_dimension p.packing_large j
  let hf := childProductAffine_injective p.packing_dimension p.packing_large j
  have hrest := (S.mesh.child_copies j).2.2
  have htr := complexTraceHulls_eq_of_restriction S.mesh.frame
    (simplicialComplexAffineImage S.mesh.cap f hf)
    (childProduct p.packing_dimension p.packing_large j '' frontier (rootOpen n p.M))
    (hrest.2.trans hrest.1.symm)
  have htr' := htr.trans (complexTraceHulls_affineImage S.mesh.cap f hf
    (frontier (rootOpen n p.M)))
  rw [← G.child_frontier_join i,physicalTraceHulls_eq S.sourceFrameMesh S.mesh.frame rfl,
    htr',
    ← G.root_frontier_join,physicalTraceHulls_eq S.capMesh S.mesh.cap rfl]
  simp only [Set.image_image]
  congr 1
  funext A
  change (fun z => (coordHomeomorph n).symm (f z)) '' A=
    (fun z => (G.child i).apply ((coordHomeomorph n).symm z)) '' A
  ext x
  constructor
  · rintro ⟨z,hz,hzx⟩
    exact ⟨z,hz,(G.child_join i z).symm.trans hzx⟩
  · rintro ⟨z,hz,hzx⟩
    exact ⟨z,hz,(G.child_join i z).trans hzx⟩

theorem frameAffineEquivalences (s : simplicialTopCells S.sourceFrameMesh.complex) :
    ∃ a : E (n+2) ≃ᵃ[ℝ] E (n+2), EqOn S.map a (simplicialTopCellHull S.sourceFrameMesh.complex s) :=
  faceAffine_top_equivalences S.mesh.physicalFrame S.map S.faceAffine s

def frameMesh : BoundaryFittedMesh G.frame :=
  RitzPk.Completion.piecewiseAffineMeshImageOn S.sourceFrameMesh S.map S.frameAffineEquivalences
    G.frame (by
      rw [← constantNetwork_physicalDomain_eq G S.mesh]
      exact S.frameImage)

theorem frameMesh_complex : S.frameMesh.complex=S.networks.ambientComplex := by
  rw [S.ambient_eq]
  rfl

theorem final_root_match : traceFaceSets S.frameMesh
    (frontier (G.parent : Set (E (n+2))))=
    traceFaceSets S.capMesh (frontier (G.parent : Set (E (n+2)))) := by
  rw [frameMesh,traceFaceSets_imageOn_fixed S.sourceFrameMesh S.map S.frameAffineEquivalences]
  · exact S.source_root_match
  · intro x hx
    exact S.trueBoundary_fixed x (Or.inl hx)

theorem final_child_match (i : Fin p.childCount) :
    traceFaceSets S.frameMesh ((G.child i).apply '' frontier (G.parent : Set (E (n+2))))=
      (fun A => (G.child i).apply '' A) ''
        traceFaceSets S.capMesh (frontier (G.parent : Set (E (n+2)))) := by
  rw [frameMesh,traceFaceSets_imageOn_fixed S.sourceFrameMesh S.map S.frameAffineEquivalences]
  · exact S.source_child_match i
  · intro x hx
    exact S.trueBoundary_fixed x (Or.inr (mem_iUnion.mpr ⟨i,hx⟩))

/-- Every physical-geometry field is assembled from the actual prepared
source and protected shell.  The source trial and normal-gap fields are
not part of this record and are not asserted by this constructor. -/
def physicalGeometry : PhysicalFrameGeometry (n+2) where
  parent := G.parent
  frame := G.frame
  outer := S.outer C
  collar := S.collar C
  parentCompactInOuter := by
    rw [← G.parent_join_image,← (coordHomeomorph n).symm.image_closure]
    exact Set.image_mono C.enclosure.parent_inside_outer
  parentNonempty := G.parentNonempty
  outerBounded := by
    have hc := C.enclosure.outer_compact.image (coordHomeomorph n).symm.continuous
    exact hc.isBounded.subset (Set.image_mono interior_subset)
  count := p.childCount
  countPos := p.childCount_pos
  child := G.child
  childInterior := G.childInterior
  childDisjoint := G.childDisjoint
  frameEq := G.frame_eq
  frameConnected := G.frameConnected
  collarEq := by
    change (coordHomeomorph n).symm ''
      (interior (convexHull ℝ (range C.enclosure.basis)) \ closure (rootOpen n p.M))=_
    rw [Set.image_sdiff (coordHomeomorph n).symm.injective,
      (coordHomeomorph n).symm.image_closure,G.parent_join_image]
    rfl
  frameMesh := S.frameMesh
  capMesh := S.capMesh
  collarMesh := S.collarMesh C
  rootMatch := S.final_root_match
  collarMatch := S.collar_root_match C
  childMatch := S.final_child_match

end PreparedPacketShear
end RitzPk.Completion.HighDim
