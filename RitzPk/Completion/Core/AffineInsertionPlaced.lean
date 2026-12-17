import RitzPk.Completion.Core.AffineInsertionSimilarity
import RitzPk.Completion.Core.AffineInsertionSubmesh
import RitzMain.Realization.PhysicalHostCappedFilling

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open scoped Classical BigOperators

variable {n k : ℕ} {D : TopologicalSpace.Opens (E (n+1))}
local instance (priority := high) : DecidableEq (E (n+1)) := fun a b => Classical.propDecidable (a=b)

def affinePlacedOpen (c : E (n+1)) {r : ℝ} (hr : 0 < r)
    (D : TopologicalSpace.Opens (E (n+1))) : TopologicalSpace.Opens (E (n+1)) :=
  similarityImageOpen (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' D

/-- The actual positive-dilation mesh, on the actual open image. -/
def affinePlacedMesh (M : BoundaryFittedMesh D) (c : E (n+1))
    {r : ℝ} (hr : 0 < r) : BoundaryFittedMesh (affinePlacedOpen c hr D) where
  complex := physicalPlacedStageComplex M.complex c r hr
  finite_faces := simplicialComplexAffineImage_finite_faces _ _ _ M.finite_faces
  carrier_eq := by
    rw [physicalPlacedStageComplex_space, M.carrier_eq]
    exact (similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne').image_closure _
  interior_fit := by
    intro t
    obtain ⟨s, hs, hc, hHull⟩ :=
      RitzMain.Geometry.Collar.physicalPlacedStageComplex_preimage_fullFace
        M.complex c r hr t.property.1 t.property.2
    change interior (convexHull ℝ (t.val : Set (E (n+1)))) ⊆ _
    rw [hHull, ← physicalSectionScale_image_interior c r hr]
    exact Set.image_mono (M.interior_fit ⟨s, hs, hc⟩)
  boundary_fit := by
    intro x hx
    change x ∈ frontier (physicalSectionScale c r '' (D : Set (E (n+1)))) at hx
    rw [← RitzMain.Geometry.Collar.physicalSectionScale_image_frontier c r hr] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨s, hs, hys, hB⟩ := M.boundary_fit y hy
    refine ⟨s.image (physicalSectionScaleAffine c r),
      simplicialComplexAffineImage_image_face M.complex (physicalSectionScaleAffine c r) (physicalSectionScale_injective c hr.ne') hs, ?_, ?_⟩
    · rw [convexHull_finset_affineImage]
      exact mem_image_of_mem _ hys
    · change convexHull ℝ (s.image (physicalSectionScaleAffine c r) : Set (E (n+1))) ⊆
        frontier (physicalSectionScale c r '' (D : Set (E (n+1))))
      rw [convexHull_finset_affineImage,
        ← RitzMain.Geometry.Collar.physicalSectionScale_image_frontier c r hr]
      exact Set.image_mono hB

def affinePlacedTopCell (M : BoundaryFittedMesh D) (c : E (n+1))
    {r : ℝ} (hr : 0 < r) (s : simplicialTopCells M.complex) :
    simplicialTopCells (affinePlacedMesh M c hr).complex :=
  ⟨s.val.image (physicalSectionScaleAffine c r),
    simplicialComplexAffineImage_image_face M.complex (physicalSectionScaleAffine c r) (physicalSectionScale_injective c hr.ne') s.property.1,
    (Finset.card_image_of_injective _ (show Function.Injective (physicalSectionScaleAffine c r) from physicalSectionScale_injective c hr.ne')).trans s.property.2⟩

theorem affinePlacedTopCell_bijective (M : BoundaryFittedMesh D) (c : E (n+1))
    {r : ℝ} (hr : 0 < r) : Function.Bijective (affinePlacedTopCell M c hr) := by
  constructor
  · intro s t h
    apply Subtype.ext
    exact Finset.image_injective (physicalSectionScale_injective c hr.ne')
      (congrArg Subtype.val h)
  · intro t
    obtain ⟨s, hs, he⟩ := (simplicialComplexAffineImage_mem_faces M.complex
      (physicalSectionScaleAffine c r) (physicalSectionScale_injective c hr.ne') t.val).mp
        t.property.1
    have hc := t.property.2
    rw [he, Finset.card_image_of_injective _ (show Function.Injective (physicalSectionScaleAffine c r) from physicalSectionScale_injective c hr.ne')] at hc
    exact ⟨⟨s, hs, hc⟩, Subtype.ext he.symm⟩

def affinePlacedTopCellEquiv (M : BoundaryFittedMesh D) (c : E (n+1))
    {r : ℝ} (hr : 0 < r) :
    simplicialTopCells M.complex ≃ simplicialTopCells (affinePlacedMesh M c hr).complex :=
  Equiv.ofBijective (affinePlacedTopCell M c hr) (affinePlacedTopCell_bijective M c hr)

theorem affinePlacedTopCell_hull (M : BoundaryFittedMesh D) (c : E (n+1))
    {r : ℝ} (hr : 0 < r) (s : simplicialTopCells M.complex) :
    simplicialTopCellHull (affinePlacedMesh M c hr).complex (affinePlacedTopCell M c hr s) =
      physicalSectionScale c r '' simplicialTopCellHull M.complex s := by
  change convexHull ℝ (s.val.image (physicalSectionScaleAffine c r) : Set (E (n+1))) = _
  rw [convexHull_finset_affineImage] <;> rfl

/-- The separate regular-open hypothesis is used only for this local
convex patch. The ambient Ω is not identified with any carrier interior. -/
def affineMeshConvexCover (M : BoundaryFittedMesh D)
    (hconv : Convex ℝ (closure (D : Set (E (n+1)))))
    (hactual : (D : Set (E (n+1))) = interior (closure (D : Set (E (n+1)))))
    (hne : (D : Set (E (n+1))).Nonempty) :
    letI : Fintype (simplicialTopCells M.complex) :=
      (simplicialTopCells_finite _ M.finite_faces).fintype
    ConvexCellCover D (simplicialTopCellHull M.complex) := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  exact {
    cellCompact := simplicialTopCellHull_isCompact M.complex
    cellConvex := fun _ => convex_convexHull ℝ _
    cellInterior := topCellInterior_nonempty M.complex
    unionConvex := by rw [boundaryFittedTopCellUnion_eq_closure M]; exact hconv
    unionInterior := by rw [boundaryFittedTopCellUnion_eq_closure M, ← hactual]; exact hne
    domain_eq := by rw [boundaryFittedTopCellUnion_eq_closure M]; exact hactual }

/-- Reindex a member of the image full cell-cover space onto the entire
literal placed mesh. The actual H01 member is unchanged. -/
def affinePlacedCoverFullPk
    (M : BoundaryFittedMesh D) (c : E (n+1)) {r : ℝ} (hr : 0 < r)
    (G : letI : Fintype (simplicialTopCells M.complex) :=
      (simplicialTopCells_finite _ M.finite_faces).fintype
      ConvexCellCover D (simplicialTopCellHull M.complex)) :
    letI : Fintype (simplicialTopCells M.complex) :=
      (simplicialTopCells_finite _ M.finite_faces).fintype
    (affineSimilarityCover G (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne').fullSpace
      (fun _ => k) →ₗ[ℝ] simplicialFullPk (affinePlacedOpen c hr D) k
        (affinePlacedMesh M c hr).complex := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  refine {
    toFun := fun z => ⟨z.val, ?_⟩
    map_add' := fun _ _ => Subtype.ext rfl
    map_smul' := fun _ _ => Subtype.ext rfl }
  apply (mem_simplicialFullPk_iff _ k _ z.val).mpr
  intro t ht hc
  obtain ⟨s, hs⟩ := (affinePlacedTopCell_bijective M c hr).2 ⟨t, ht, hc⟩
  have hp := (mem_fullAffineP_iff _ (fun _ : simplicialTopCells M.complex => k)
    (fun i => similarityMap (LinearIsometryEquiv.refl ℝ (E (n+1))) c r ''
      simplicialTopCellHull M.complex i) _ _ z.val).mp z.property s
  obtain ⟨a, ha⟩ := hp
  refine ⟨a, ?_⟩
  change H01_value (affinePlacedOpen c hr D) z.val =ᵐ[
    volume.restrict (simplicialTopCellHull (affinePlacedMesh M c hr).complex ⟨t, ht, hc⟩)]
      evalPolynomial a
  rw [← hs, affinePlacedTopCell_hull]
  exact ha

/-- Every free tuple on the literal placed mesh pulls back by the actual
top-cell bijection. This is a reindexing only: it imposes no boundary
condition and leaves each physical polynomial unchanged. -/
def affinePlacedFreeProbe (M : BoundaryFittedMesh D) (c : E (n+1))
    {r : ℝ} (hr : 0 < r)
    (p : matchedLocalPk (fun _ : simplicialTopCells (affinePlacedMesh M c hr).complex => k)
      (simplicialTopCellHull (affinePlacedMesh M c hr).complex)) :
    matchedLocalPk (fun _ : simplicialTopCells M.complex => k)
      (fun i => similarityMap (LinearIsometryEquiv.refl ℝ (E (n+1))) c r ''
        simplicialTopCellHull M.complex i) :=
  ⟨fun i => p.val (affinePlacedTopCell M c hr i), by
    intro i j x hi hj
    apply p.property (affinePlacedTopCell M c hr i) (affinePlacedTopCell M c hr j) x
    · rw [affinePlacedTopCell_hull]
      exact hi
    · rw [affinePlacedTopCell_hull]
      exact hj⟩

/-- Reindex the actual polynomial/Sobolev sum by a bijection, rather than
merely a covering or a dimension argument. Every original whole cell is
counted exactly once. -/
theorem affinePlacedFreeProbe_pairing (M : BoundaryFittedMesh D) (c : E (n+1))
    {r : ℝ} (hr : 0 < r)
    (p : matchedLocalPk (fun _ : simplicialTopCells (affinePlacedMesh M c hr).complex => k)
      (simplicialTopCellHull (affinePlacedMesh M c hr).complex))
    (z : H01 (affinePlacedOpen c hr D)) :
    letI : Fintype (simplicialTopCells M.complex) :=
      (simplicialTopCells_finite _ M.finite_faces).fintype
    affineFreePairing (fun _ => k)
      (fun i => similarityMap (LinearIsometryEquiv.refl ℝ (E (n+1))) c r ''
        simplicialTopCellHull M.complex i) (affinePlacedFreeProbe M c hr p) z =
      affineLocalPairing (affinePlacedMesh M c hr) p z := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  letI : Fintype (simplicialTopCells (affinePlacedMesh M c hr).complex) :=
    (simplicialTopCells_finite _ (affinePlacedMesh M c hr).finite_faces).fintype
  unfold affineFreePairing affineLocalPairing
  apply Fintype.sum_equiv (affinePlacedTopCellEquiv M c hr)
  intro i
  change (∫ x in similarityMap (LinearIsometryEquiv.refl ℝ (E (n+1))) c r ''
      simplicialTopCellHull M.complex i,
      inner ℝ (gradient (p.val (affinePlacedTopCell M c hr i)).val x)
        (H01_gradient (affinePlacedOpen c hr D) z x)) =
    ∫ x in simplicialTopCellHull (affinePlacedMesh M c hr).complex
      (affinePlacedTopCell M c hr i),
      inner ℝ (gradient (p.val (affinePlacedTopCell M c hr i)).val x)
        (H01_gradient (affinePlacedOpen c hr D) z x)
  rw [affinePlacedTopCell_hull] <;> rfl

/-- The actual image cells form an AE partition, because they are
bijectively the whole top cells of the actual placed mesh. -/
theorem affinePlacedCells_aeDisjoint (M : BoundaryFittedMesh D) (c : E (n+1))
    {r : ℝ} (hr : 0 < r) :
    Pairwise (fun i j : simplicialTopCells M.complex => AEDisjoint volume
      (similarityMap (LinearIsometryEquiv.refl ℝ (E (n+1))) c r ''
        simplicialTopCellHull M.complex i)
      (similarityMap (LinearIsometryEquiv.refl ℝ (E (n+1))) c r ''
        simplicialTopCellHull M.complex j)) := by
  intro i j hij
  have hne : affinePlacedTopCell M c hr i ≠ affinePlacedTopCell M c hr j :=
    fun h => hij ((affinePlacedTopCell_bijective M c hr).1 h)
  have h := boundaryFittedTopCells_aeDisjoint (affinePlacedMesh M c hr) hne
  simpa only [affinePlacedTopCell_hull] using! h

end RitzPk.Completion
