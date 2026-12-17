import RitzPk.Completion.Geometry.PersistentReferenceHeights
import RitzPk.Completion.Geometry.PersistentReferenceRawSubdivision

/-!
# Actual persistent order after one whole-boundary replacement

The kept set is the literal old finite physical vertex union. A kept old
vertex lying in any old cell is one of that cell's own physical vertices,
by whole-face compatibility. Thus no kept-kept height collision occurs in
a new cell. Fresh values are supplied by the finite explicit extension.
Every exterior permutation is retained literally; only inserted cells are
sorted. Reconstructing the affine height therefore preserves every old
exterior piece and every whole outer host face, at all points.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set FixedChart
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The retained vertices are actual physical points, even on curved
cells. This is not a new arbitrary rank on the replacement mesh. -/
def keptVertices (M : MappedMesh D) : Set (E d) :=
  (finiteVertexUnion (physicalVertex M) : Set (E d))

theorem physicalVertex_mem_kept (M : MappedMesh D) (i : Fin M.n) (a : Fin (d+1)) :
    physicalVertex M i a∈keptVertices M := mem_finiteVertexUnion (physicalVertex M) i a

theorem mem_keptVertices_iff (M : MappedMesh D) (x : E d) :
    x∈keptVertices M ↔ ∃i a,physicalVertex M i a=x := by
  unfold keptVertices finiteVertexUnion
  rw [Finset.mem_coe]
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]

/-- A vertex cannot lie in the relative interior of an unrecorded old
face. The original affine compatibility identifies its actual old label. -/
theorem physicalVertex_mem_other_cell (R : FixedRealization D)
    (i j : Fin R.mesh.n) (a : Fin (d+1))
    (hx : physicalVertex R.mesh i a∈(R.mesh.T j).cell) :
    physicalVertex R.mesh i a∈range (physicalVertex R.mesh j) := by
  by_cases hij : i=j
  · subst j
    exact mem_range_self a
  obtain ⟨s,t,hs,ht⟩ := R.faceToFace i j hij
  have ha : a∈s := (physical_vertex_mem_face_iff R.mesh i s a).mp
    (hs ▸ ⟨physicalVertex_mem R.mesh i a,hx⟩)
  exact (shared_vertex_indices R.mesh R.compatible i j hij s t hs.symm ht.symm a).mp ha

theorem keptVertex_mem_cell (R : FixedRealization D) (i : Fin R.mesh.n)
    {x : E d} (hx : x∈keptVertices R.mesh) (hcell : x∈(R.mesh.T i).cell) :
    x∈range (physicalVertex R.mesh i) := by
  obtain ⟨j,a,rfl⟩ := (mem_keptVertices_iff R.mesh x).mp hx
  exact physicalVertex_mem_other_cell R j i a hcell

section Replacement
variable (R : FixedRealization D) (O : Order R.mesh) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))

/-- Every new cell's retained vertices lie in one actual old vertex set:
the old parent already provided by the literal replacement constructor. -/
theorem replacement_retained_vertices (i : Fin (FixedHost.mesh R host N).n) :
    ∃j : Fin R.mesh.n,∀a,
      physicalVertex (FixedHost.mesh R host N) i a∈keptVertices R.mesh →
      physicalVertex (FixedHost.mesh R host N) i a∈range (physicalVertex R.mesh j) := by
  refine ⟨FixedHost.parent R host N i,?_⟩
  intro a ha
  exact keptVertex_mem_cell R _ ha
    (FixedHost.cell_subset_parent R host N i
      (physicalVertex_mem (FixedHost.mesh R host N) i a))

/-- The full finite prescribed-height extension, before retaining the
old exterior permutations literally. -/
def replacementBaseOrder : Order (FixedHost.mesh R host N) :=
  replacementOrder_of_retained_vertices R O (FixedHost.mesh R host N)
    (keptVertices R.mesh) (replacement_retained_vertices R host N)

@[simp] theorem replacementBaseOrder_rank_old_vertex (i : Fin R.mesh.n) (a : Fin (d+1)) :
    (replacementBaseOrder R O host N).rank (physicalVertex R.mesh i a)=
      O.rank (physicalVertex R.mesh i a) := by
  rw [replacementBaseOrder,replacementOrder_of_retained_vertices_preserves
    R O (FixedHost.mesh R host N) (keptVertices R.mesh) _
    (physicalVertex_mem_kept R.mesh i a),height_vertex]

@[simp] theorem replacement_exterior_vertices (i : Fin R.mesh.n) (hi : i≠host) :
    (FixedHost.mesh R host N).vertices (FixedHost.exteriorIndex R host N i hi)=
      R.mesh.vertices i := by
  simp only [FixedHost.mesh,FixedHost.exteriorIndex,Equiv.symm_apply_apply,FixedHost.vertices]

@[simp] theorem replacement_inserted_vertices (s : simplicialTopCells N.complex) :
    (FixedHost.mesh R host N).vertices (FixedHost.insertedIndex R host N s)=
      physicalTopCellBasis N.complex s := by
  simp only [FixedHost.mesh,FixedHost.insertedIndex,Equiv.symm_apply_apply,FixedHost.vertices]

@[simp] theorem replacement_exterior_physicalVertex (i : Fin R.mesh.n) (hi : i≠host)
    (a : Fin (d+1)) :
    physicalVertex (FixedHost.mesh R host N) (FixedHost.exteriorIndex R host N i hi) a=
      physicalVertex R.mesh i a := by
  rw [physicalVertex,FixedHost.exterior_cell,replacement_exterior_vertices]
  rfl

@[simp] theorem replacement_inserted_physicalVertex (s : simplicialTopCells N.complex)
    (a : Fin (d+1)) :
    physicalVertex (FixedHost.mesh R host N) (FixedHost.insertedIndex R host N s) a=
      (R.mesh.T host).forward (physicalTopCellBasis N.complex s a) := by
  rw [physicalVertex,FixedHost.inserted_cell,replacement_inserted_vertices]
  rfl

def replacementPermutation (a : Fin (FixedHost.mesh R host N).n) :
    Equiv.Perm (Fin (d+1)) :=
  match (FixedHost.enumeration R host N).symm a with
  | .inl i => O.permutation i.val
  | .inr _ => (replacementBaseOrder R O host N).permutation a

@[simp] theorem replacementPermutation_exterior (i : Fin R.mesh.n) (hi : i≠host) :
    replacementPermutation R O host N (FixedHost.exteriorIndex R host N i hi)=O.permutation i := by
  simp only [replacementPermutation,FixedHost.exteriorIndex,Equiv.symm_apply_apply]

@[simp] theorem replacementPermutation_inserted (s : simplicialTopCells N.complex) :
    replacementPermutation R O host N (FixedHost.insertedIndex R host N s)=
      (replacementBaseOrder R O host N).permutation (FixedHost.insertedIndex R host N s) := by
  simp only [replacementPermutation,FixedHost.insertedIndex,Equiv.symm_apply_apply]

/-- Exterior cell order is literally inherited; inserted cells use the
constructed finite real-height sorting. -/
def wholeBoundaryOrder : Order (FixedHost.mesh R host N) where
  rank := (replacementBaseOrder R O host N).rank
  permutation := replacementPermutation R O host N
  strictMono a := by
    rcases FixedHost.index_cases R host N a with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
    · rw [replacementPermutation_exterior]
      simpa only [Function.comp_def,replacement_exterior_physicalVertex,
        replacementBaseOrder_rank_old_vertex] using O.strictMono i
    · rw [replacementPermutation_inserted]
      exact (replacementBaseOrder R O host N).strictMono _

@[simp] theorem wholeBoundaryOrder_rank_old_vertex (i : Fin R.mesh.n) (a : Fin (d+1)) :
    (wholeBoundaryOrder R O host N).rank (physicalVertex R.mesh i a)=
      O.rank (physicalVertex R.mesh i a) := replacementBaseOrder_rank_old_vertex R O host N i a

@[simp] theorem wholeBoundaryOrder_permutation_exterior (i : Fin R.mesh.n) (hi : i≠host) :
    (wholeBoundaryOrder R O host N).permutation (FixedHost.exteriorIndex R host N i hi)=
      O.permutation i := replacementPermutation_exterior R O host N i hi

@[simp] theorem wholeBoundaryOrder_orderedBasis_exterior (i : Fin R.mesh.n) (hi : i≠host) :
    orderedReferenceBasis (FixedHost.mesh R host N) (wholeBoundaryOrder R O host N)
      (FixedHost.exteriorIndex R host N i hi)=orderedReferenceBasis R.mesh O i := by
  ext a
  simp only [orderedReferenceBasis_apply,wholeBoundaryOrder_permutation_exterior,
    replacement_exterior_vertices]

/-- Every exterior affine piece is exactly the same map, not merely
close to the preceding height on vertices. -/
theorem wholeBoundaryOrder_referenceHeight_exterior (i : Fin R.mesh.n) (hi : i≠host) :
    referenceHeight (FixedHost.mesh R host N) (wholeBoundaryOrder R O host N)
      (FixedHost.exteriorIndex R host N i hi)=referenceHeight R.mesh O i := by
  apply AffineMap.ext_on (FixedChart.referenceBasis R.mesh i).tot
  rintro _ ⟨a,rfl⟩
  calc
    _=(wholeBoundaryOrder R O host N).rank
        (physicalVertex (FixedHost.mesh R host N) (FixedHost.exteriorIndex R host N i hi) a) := by
      simpa only [replacement_exterior_vertices] using!
        CompatibleNodal.referencePiece_vertex (FixedHost.mesh R host N)
          (wholeBoundaryOrder R O host N).rank (FixedHost.exteriorIndex R host N i hi) a
    _=O.rank (physicalVertex R.mesh i a) := by
      rw [replacement_exterior_physicalVertex,wholeBoundaryOrder_rank_old_vertex]
    _=_ := (CompatibleNodal.referencePiece_vertex R.mesh O.rank i a).symm

/-- Reconstructing the new compatible affine pieces preserves the whole
physical height on every exterior cell, including all its closed faces. -/
theorem wholeBoundaryOrder_height_exterior
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex)
    (i : Fin R.mesh.n) (hi : i≠host) :
    EqOn (height (replacementRawSubdivision R host N hboundary).realization
      (wholeBoundaryOrder R O host N)) (height R O) (R.mesh.T i).cell := by
  intro x hx
  have hx' : x∈((FixedHost.mesh R host N).T (FixedHost.exteriorIndex R host N i hi)).cell := by
    simpa only [FixedHost.exterior_cell] using hx
  calc
    _=referenceHeight (FixedHost.mesh R host N) (wholeBoundaryOrder R O host N)
        (FixedHost.exteriorIndex R host N i hi)
        (((FixedHost.mesh R host N).T (FixedHost.exteriorIndex R host N i hi)).inverse x) :=
      height_on_cell (replacementRawSubdivision R host N hboundary).realization
        (wholeBoundaryOrder R O host N) _ hx'
    _=referenceHeight R.mesh O i ((R.mesh.T i).inverse x) := by
      rw [wholeBoundaryOrder_referenceHeight_exterior,FixedHost.exterior_cell]
    _=height R O x := (height_on_cell R O i hx).symm

/-- The actual complete retained face is a face of one inserted cell.
Affine uniqueness on its old vertices preserves the height everywhere
on that face, including points shared only with the reservoir boundary. -/
theorem wholeBoundaryOrder_height_face
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex)
    (s : Finset (Fin (d+1))) (hsne : s.Nonempty) (hsproper : s≠Finset.univ) :
    EqOn (height (replacementRawSubdivision R host N hboundary).realization
      (wholeBoundaryOrder R O host N)) (height R O) (R.mesh.physicalFace host s) := by
  let b := FixedChart.referenceBasis R.mesh host
  let f : Finset (E d) := s.image b
  have hfN : f∈N.complex.faces :=
    FixedHost.original_boundary_face_mem R host N hboundary s hsne hsproper
  have hspace : N.complex.space=convexHull ℝ (range b) := by
    rw [N.carrier_eq,FixedHost.referenceOpen_closure]
    exact R.mesh.refSimplex host
  obtain ⟨v,hv,hfv,hcard⟩ := simplex_filling_face_contained_full_face
    b N.complex N.finite_faces hspace hfN
  let t : simplicialTopCells N.complex := ⟨v,hv,hcard⟩
  let j := FixedHost.insertedIndex R host N t
  let Q := wholeBoundaryOrder R O host N
  have hvertices : R.mesh.vertices host '' (s:Set (Fin (d+1)))⊆(t.val:Set (E d)) := by
    rintro _ ⟨a,ha,rfl⟩
    exact hfv (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
  have hface : R.mesh.referenceFace host s⊆simplicialTopCellHull N.complex t :=
    convexHull_mono hvertices
  have hpieces : EqOn (referenceHeight (FixedHost.mesh R host N) Q j)
      (referenceHeight R.mesh O host) (R.mesh.referenceFace host s) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨a,ha,rfl⟩
    have harange : R.mesh.vertices host a∈range (physicalTopCellBasis N.complex t) := by
      rw [range_physicalTopCellBasis]
      exact hvertices (mem_image_of_mem _ ha)
    obtain ⟨c,hc⟩ := harange
    calc
      _=referenceHeight (FixedHost.mesh R host N) Q j
          ((FixedHost.mesh R host N).vertices j c) := by
        rw [replacement_inserted_vertices,hc]
      _=Q.rank (physicalVertex (FixedHost.mesh R host N) j c) :=
        CompatibleNodal.referencePiece_vertex (FixedHost.mesh R host N) Q.rank j c
      _=Q.rank (physicalVertex R.mesh host a) := by
        rw [replacement_inserted_physicalVertex,hc]
        rfl
      _=O.rank (physicalVertex R.mesh host a) := wholeBoundaryOrder_rank_old_vertex R O host N host a
      _=_ := (CompatibleNodal.referencePiece_vertex R.mesh O.rank host a).symm
  rintro _ ⟨x,hx,rfl⟩
  have hxnew : x∈((FixedHost.mesh R host N).T j).refCell := by
    rw [FixedHost.inserted_cell]
    exact hface hx
  calc
    _=referenceHeight (FixedHost.mesh R host N) Q j x := by
      have h := height_pullback (replacementRawSubdivision R host N hboundary).realization Q j hxnew
      change height (replacementRawSubdivision R host N hboundary).realization Q
        (((FixedHost.mesh R host N).T j).forward x) =
          referenceHeight (FixedHost.mesh R host N) Q j x at h
      rw [FixedHost.inserted_cell] at h
      exact h
    _=referenceHeight R.mesh O host x := hpieces hx
    _=_ := (height_pullback R O host (FixedChart.referenceFace_subset R.mesh host s hx)).symm

/-- Every genuine reference frontier point lies on a complete old facet;
therefore its exact inherited height is preserved after replacement. -/
theorem wholeBoundaryOrder_height_reference_frontier (hd : 0<d)
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    EqOn (fun x=>height (replacementRawSubdivision R host N hboundary).realization
      (wholeBoundaryOrder R O host N) ((R.mesh.T host).forward x))
      (fun x=>height R O ((R.mesh.T host).forward x)) (frontier (R.mesh.T host).refCell) := by
  intro x hx
  obtain ⟨a,ha⟩ := FixedHost.reference_frontier_mem_facet R.mesh host hx
  have hcard : (Finset.univ.erase a).card=d := by simp
  have hsne : (Finset.univ.erase a).Nonempty := Finset.card_pos.mp (hcard.symm ▸ hd)
  have hsproper : Finset.univ.erase a≠Finset.univ := by
    intro he
    have hh := congrArg Finset.card he
    rw [hcard,Finset.card_univ,Fintype.card_fin] at hh
    omega
  exact wholeBoundaryOrder_height_face R O host N hboundary _ hsne hsproper
    (mem_image_of_mem _ ha)

end Replacement

end RitzPk.Completion.Geometry.PersistentReference
