import RitzPk.Completion.Geometry.PersistentReferenceRawSubdivision
import RitzPk.Completion.Geometry.PersistentReferenceGridAlgebra
import RitzPk.Completion.Geometry.PersistentReferenceHeights

/-!
# The actual inherited order on the actual refined mesh

Each genuine top cell is matched to one of its generating ordered-grid
chains. Its new physical height is the old compatible affine height.
The chain is strictly increasing for that height, so its vertex
permutation supplies a concrete `Order`; no new vertex ranking is used.
The new affine interpolation equals the old height on every physical
cell. The ordered child chart is consequently the exact positive
coordinate similarity of its parent's ordered chart.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement Set
open scoped Classical

section VertexMatching
variable {X : Type*} {n : ℕ}

theorem vertexPreimage_exists (u v : Fin n → X) (hrange : range u = range v)
    (a : Fin n) : ∃ b, u b = v a := by
  change v a ∈ range u
  rw [hrange]
  exact mem_range_self a

def vertexPreimage (u v : Fin n → X) (hrange : range u = range v)
    (a : Fin n) : Fin n := (vertexPreimage_exists u v hrange a).choose

theorem vertexPreimage_spec (u v : Fin n → X) (hrange : range u = range v)
    (a : Fin n) : u (vertexPreimage u v hrange a) = v a :=
  (vertexPreimage_exists u v hrange a).choose_spec

/-- The actual vertex correspondence, in the direction needed by `Order`. -/
def matchingPermutation (u v : Fin n → X) (hu : Function.Injective u)
    (hv : Function.Injective v) (hrange : range u = range v) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (vertexPreimage u v hrange) ⟨by
    intro a b he
    apply hv
    exact (vertexPreimage_spec u v hrange a).symm.trans
      ((congrArg u he).trans (vertexPreimage_spec u v hrange b)), by
    intro a
    have ha : u a ∈ range v := by rw [← hrange]; exact mem_range_self a
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, hu ((vertexPreimage_spec u v hrange b).trans hb)⟩⟩

@[simp] theorem matchingPermutation_apply (u v : Fin n → X)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hrange : range u = range v) (a : Fin n) :
    u (matchingPermutation u v hu hv hrange a) = v a :=
  vertexPreimage_spec u v hrange a

/-- A finite vertex set has only one enumeration increasing for a given
height. This also removes any ambiguity in a chosen redundant grid label. -/
theorem ordered_vertices_unique {α : Type*} [LinearOrder α]
    (h : X → α) (u v : Fin n → X)
    (hu : StrictMono (h ∘ u)) (hv : StrictMono (h ∘ v))
    (hrange : range u = range v) : u = v := by
  have hui : Function.Injective u := fun a b he => hu.injective (congrArg h he)
  have hvi : Function.Injective v := fun a b he => hv.injective (congrArg h he)
  let e := matchingPermutation u v hui hvi hrange
  have hemono : StrictMono e := by
    intro a b hab
    apply hu.lt_iff_lt.mp
    change h (u (e a)) < h (u (e b))
    simp only [e, matchingPermutation_apply]
    exact hv hab
  have he : ∀ a, e a = a := fun a =>
    finOrderEmbedding_apply_eq (OrderEmbedding.ofStrictMono e hemono) a
  funext a
  calc
    u a = u (e a) := by rw [he]
    _ = v a := matchingPermutation_apply u v hui hvi hrange a

end VertexMatching

namespace Grid
variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

local instance inheritedGridLabelFintype (N : ℕ) (hN : 0 < N) :
    Fintype (OrderedGridCellLabel d N hN) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

/-- Top-cell surjectivity selects a genuine chain label. The construction
does not require that redundant generating labels be injective. -/
def chainLabel (M : MappedMesh D) (O : Order M) (N : ℕ) (hN : 0 < N)
    (a : Index M O N hN) : OrderedGridCellLabel d N hN :=
  (basisTopIndex_surj (bases M O a.1 N hN)
    (macroGridBases_inter (orderedReferenceBasis M O a.1) N hN) a.2).choose

theorem chainLabel_index (M : MappedMesh D) (O : Order M) (N : ℕ) (hN : 0 < N)
    (a : Index M O N hN) :
    basisTopIndex (bases M O a.1 N hN)
      (macroGridBases_inter (orderedReferenceBasis M O a.1) N hN)
      (chainLabel M O N hN a) = a.2 :=
  (basisTopIndex_surj (bases M O a.1 N hN)
    (macroGridBases_inter (orderedReferenceBasis M O a.1) N hN) a.2).choose_spec

theorem fineBasis_range_chain (M : MappedMesh D) (O : Order M) (N : ℕ) (hN : 0 < N)
    (a : Index M O N hN) :
    range (fineBasis M O N hN a) =
      range (bases M O a.1 N hN (chainLabel M O N hN a)) := by
  rw [fineBasis, range_physicalTopCellBasis]
  have ht := congrArg Subtype.val (chainLabel_index M O N hN a)
  change basisCellVertices (bases M O a.1 N hN (chainLabel M O N hN a)) = a.2.val at ht
  rw [← ht, coe_basisCellVertices]

def chainPermutation (M : MappedMesh D) (O : Order M) (N : ℕ) (hN : 0 < N)
    (a : Index M O N hN) : Equiv.Perm (Fin (d+1)) :=
  matchingPermutation (fineBasis M O N hN a)
    (bases M O a.1 N hN (chainLabel M O N hN a))
    (fineBasis M O N hN a).ind.injective
    (bases M O a.1 N hN (chainLabel M O N hN a)).ind.injective
    (fineBasis_range_chain M O N hN a)

@[simp] theorem chainPermutation_apply (M : MappedMesh D) (O : Order M)
    (N : ℕ) (hN : 0 < N) (a : Index M O N hN) (j : Fin (d+1)) :
    fineBasis M O N hN a (chainPermutation M O N hN a j) =
      bases M O a.1 N hN (chainLabel M O N hN a) j :=
  matchingPermutation_apply _ _ _ _ _ j

theorem raw_physicalVertex (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (a : Index R.mesh O N hN) (j : Fin (d+1)) :
    FixedChart.physicalVertex (rawMesh R O N hN) (enumeration R.mesh O N hN a) j =
      (R.mesh.T a.1).forward (fineBasis R.mesh O N hN a j) := by
  change (cell R.mesh O N hN ((enumeration R.mesh O N hN).symm
    (enumeration R.mesh O N hN a))).forward
      (vertices R.mesh O N hN ((enumeration R.mesh O N hN).symm
        (enumeration R.mesh O N hN a)) j) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem height_chain (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (a : Index R.mesh O N hN) (j : Fin (d+1)) :
    height R O ((R.mesh.T a.1).forward
      (bases R.mesh O a.1 N hN (chainLabel R.mesh O N hN a) j)) =
      referenceHeight R.mesh O a.1
        (bases R.mesh O a.1 N hN (chainLabel R.mesh O N hN a) j) := by
  apply height_pullback
  apply fineBasis_range_subset R.mesh O N hN a
  rw [fineBasis_range_chain]
  exact mem_range_self j

theorem height_chain_strictMono (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (a : Index R.mesh O N hN) :
    StrictMono ((height R O ∘
      FixedChart.physicalVertex (rawMesh R O N hN) (enumeration R.mesh O N hN a)) ∘
        chainPermutation R.mesh O N hN a) := by
  have hH : StrictMono
      (referenceHeight R.mesh O a.1 ∘ orderedReferenceBasis R.mesh O a.1) := by
    intro i j hij
    simpa only [Function.comp_apply, referenceHeight_ordered_vertex] using
      orderedPhysicalVertex_strictMono R.mesh O a.1 hij
  have h := height_grid_strictMono (orderedReferenceBasis R.mesh O a.1)
    (referenceHeight R.mesh O a.1) hH N hN
    (chainLabel R.mesh O N hN a).val.1 (chainLabel R.mesh O N hN a).val.2
  intro i j hij
  simp only [Function.comp_apply, raw_physicalVertex, chainPermutation_apply, height_chain]
  exact h hij

/-- The new order uses the old actual affine height and the actual grid
chain permutation. It does not rerank the finite set of new vertices. -/
def inheritedOrder (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) : Order (rawMesh R O N hN) where
  rank := height R O
  permutation i := chainPermutation R.mesh O N hN ((enumeration R.mesh O N hN).symm i)
  strictMono i := by
    simpa only [Equiv.apply_symm_apply] using
      height_chain_strictMono R O N hN ((enumeration R.mesh O N hN).symm i)

@[simp] theorem inheritedOrder_rank (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) : (inheritedOrder R O N hN).rank = height R O := rfl

/-- The actual ordered fine basis is exactly the generating grid basis,
not merely another basis with the same convex hull. -/
theorem inherited_orderedReferenceBasis (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (a : Index R.mesh O N hN) :
    orderedReferenceBasis (rawMesh R O N hN) (inheritedOrder R O N hN)
        (enumeration R.mesh O N hN a) =
      bases R.mesh O a.1 N hN (chainLabel R.mesh O N hN a) := by
  apply DFunLike.coe_injective
  funext j
  rw [orderedReferenceBasis_apply]
  change vertices R.mesh O N hN
    ((enumeration R.mesh O N hN).symm (enumeration R.mesh O N hN a))
    (chainPermutation R.mesh O N hN
      ((enumeration R.mesh O N hN).symm (enumeration R.mesh O N hN a)) j) = _
  rw [Equiv.symm_apply_apply]
  exact chainPermutation_apply R.mesh O N hN a j

theorem inherited_child_chart (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (a : Index R.mesh O N hN) :
    macroReferenceMap (orderedReferenceBasis (rawMesh R O N hN)
      (inheritedOrder R O N hN) (enumeration R.mesh O N hN a)) =
      (macroReferenceMap (orderedReferenceBasis R.mesh O a.1)).comp
        (CoordinateSimilarity.grid N hN
          (chainLabel R.mesh O N hN a).val.1
          (chainLabel R.mesh O N hN a).val.2).affine := by
  rw [inherited_orderedReferenceBasis]
  exact macro_grid_chart _ N hN _ _

/-- Every specified admissible generating label gives the same actual
ordered fine basis, even when the top-cell construction chose another
label for that finite vertex set. This is the exact version used to keep
the zero and constant-one corner cells through persistent refinement. -/
theorem inherited_orderedReferenceBasis_of_label
    (R : FixedRealization D) (O : Order R.mesh) (N : ℕ) (hN : 0 < N)
    (i : Fin R.mesh.n) (q : OrderedGridCellLabel d N hN) :
    orderedReferenceBasis (rawMesh R O N hN) (inheritedOrder R O N hN)
      (enumeration R.mesh O N hN
        ⟨i, basisTopIndex (bases R.mesh O i N hN)
          (macroGridBases_inter (orderedReferenceBasis R.mesh O i) N hN) q⟩) =
        bases R.mesh O i N hN q := by
  let a : Index R.mesh O N hN :=
    ⟨i, basisTopIndex (bases R.mesh O i N hN)
      (macroGridBases_inter (orderedReferenceBasis R.mesh O i) N hN) q⟩
  rw [inherited_orderedReferenceBasis]
  have hrange : range (bases R.mesh O i N hN (chainLabel R.mesh O N hN a)) =
      range (bases R.mesh O i N hN q) := by
    erw [← fineBasis_range_chain R.mesh O N hN a]
    change range (physicalTopCellBasis (referenceMesh R.mesh O i N hN).complex a.2) = _
    rw [range_physicalTopCellBasis]
    change (basisCellVertices (bases R.mesh O i N hN q) : Set (E d)) = _
    exact coe_basisCellVertices _
  have hH : StrictMono
      (referenceHeight R.mesh O i ∘ orderedReferenceBasis R.mesh O i) := by
    intro j l hjl
    simpa only [Function.comp_apply, referenceHeight_ordered_vertex] using
      orderedPhysicalVertex_strictMono R.mesh O i hjl
  have hstrict (r : OrderedGridCellLabel d N hN) :
      StrictMono (referenceHeight R.mesh O i ∘ bases R.mesh O i N hN r) :=
    height_grid_strictMono (orderedReferenceBasis R.mesh O i)
      (referenceHeight R.mesh O i) hH N hN r.val.1 r.val.2
  apply DFunLike.coe_injective
  exact ordered_vertices_unique (referenceHeight R.mesh O i) _ _
    (hstrict (chainLabel R.mesh O N hN a)) (hstrict q) hrange

/-- Reconstructing the inherited nodal height on a fine cell gives the
same affine function as the old parent, throughout the reference space. -/
theorem referenceHeight_inherited (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (i : Fin (rawMesh R O N hN).n) :
    referenceHeight (rawMesh R O N hN) (inheritedOrder R O N hN) i =
      referenceHeight R.mesh O (rawParent R O N hN i) := by
  apply AffineMap.ext_on (FixedChart.referenceBasis (rawMesh R O N hN) i).tot
  rintro x ⟨j, rfl⟩
  change CompatibleNodal.referencePiece (rawMesh R O N hN) (height R O) i
      ((rawMesh R O N hN).vertices i j) = _
  rw [CompatibleNodal.referencePiece_vertex]
  change height R O ((R.mesh.T (rawParent R O N hN i)).forward
      ((rawMesh R O N hN).vertices i j)) = _
  exact height_pullback R O (rawParent R O N hN i)
    (raw_referenceInto R O N hN i
      (FixedChart.reference_vertex_mem (rawMesh R O N hN) i j))

/-- The physical affine height is unchanged on the complete mesh. This
identity is the invariant needed when the next grid operation is taken. -/
theorem height_inherited_on_cell (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) (i : Fin (rawMesh R O N hN).n)
    {x : E d} (hx : x ∈ ((rawMesh R O N hN).T i).cell) :
    height (rawFixedSubdivision R O N hN).realization (inheritedOrder R O N hN) x =
      height R O x := by
  erw [height_on_cell (rawFixedSubdivision R O N hN).realization
      (inheritedOrder R O N hN) i hx,
    referenceHeight_inherited,
    height_on_cell R O (rawParent R O N hN i)
      ((rawFixedSubdivision R O N hN).physical_subset i hx)]
  rfl

theorem height_inherited_on_domain (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) {x : E d} (hx : x ∈ closure (D : Set (E d))) :
    height (rawFixedSubdivision R O N hN).realization (inheritedOrder R O N hN) x =
      height R O x := by
  rw [(rawMesh R O N hN).cover] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact height_inherited_on_cell R O N hN i hi

end Grid
end RitzPk.Completion.Geometry.PersistentReference
