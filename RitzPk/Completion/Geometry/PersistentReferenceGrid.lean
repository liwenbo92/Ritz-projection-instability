import RitzPk.Completion.Geometry.PersistentReferenceOrder
import RitzPk.Completion.Geometry.FixedChartBounds
import RitzPk.Geometry.IndexedBasisGeometry
import RitzPk.Geometry.CanonicalDualSobolev
import RitzMain.Geometry.GlobalMacroRefinement

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference.Grid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set MeasureTheory
open FixedChart
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

local instance gridLabelFintype (N : ℕ) (hN : 0 < N) :
    Fintype (OrderedGridCellLabel d N hN) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

def bases (M : MappedMesh D) (O : PersistentReference.Order M) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :=
  macroGridBases (orderedReferenceBasis M O i) N hN

def referenceDomain (M : MappedMesh D) (O : PersistentReference.Order M) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    TopologicalSpace.Opens (E d) := basisUnionOpen (bases M O i N hN)

def referenceMesh (M : MappedMesh D) (O : PersistentReference.Order M) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    BoundaryFittedMesh (referenceDomain M O i N hN) :=
  basisUnionMesh (bases M O i N hN) (macroGridBases_inter (orderedReferenceBasis M O i) N hN)

theorem referenceUnion_eq (M : MappedMesh D) (O : PersistentReference.Order M) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    basisUnion (bases M O i N hN) = (M.T i).refCell := by
  change (⋃ q : OrderedGridCellLabel d N hN,
    convexHull ℝ (range (macroGridBases (orderedReferenceBasis M O i) N hN q))) = _
  rw [iUnion_macroGridBases_hulls]
  exact orderedReferenceBasis_hull M O i

theorem referenceDomain_eq (M : MappedMesh D) (O : PersistentReference.Order M) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    (referenceDomain M O i N hN : Set (E d)) = interior (M.T i).refCell := by
  change interior (basisUnion (bases M O i N hN)) = _
  rw [referenceUnion_eq]

theorem referenceClosure_eq (M : MappedMesh D) (O : PersistentReference.Order M) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    closure (referenceDomain M O i N hN : Set (E d)) = (M.T i).refCell := by
  change closure (interior (basisUnion (bases M O i N hN))) = _
  rw [basisUnion_regular, referenceUnion_eq]

theorem referenceCover (M : MappedMesh D) (O : PersistentReference.Order M) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    (⋃ s : simplicialTopCells (referenceMesh M O i N hN).complex,
      simplicialTopCellHull (referenceMesh M O i N hN).complex s) = (M.T i).refCell :=
  (boundaryFittedTopCellUnion_eq_closure (referenceMesh M O i N hN)).trans
    (referenceClosure_eq M O i N hN)

abbrev Index (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) :=
  Σ i : Fin M.n, simplicialTopCells (referenceMesh M O i N hN).complex

instance indexFintype (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) :
    Fintype (Index M O N hN) := by
  letI : ∀ i : Fin M.n, Fintype (simplicialTopCells (referenceMesh M O i N hN).complex) :=
    fun i => (simplicialTopCells_finite _ (referenceMesh M O i N hN).finite_faces).fintype
  infer_instance

theorem index_nonempty (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) :
    Nonempty (Index M O N hN) := by
  let i : Fin M.n := ⟨0, M.nPos⟩
  let q : OrderedGridCellLabel d N hN :=
    ⟨(zeroGridBase N hN, Equiv.refl (Fin d)), orderedCellAdmissible_zeroGridBase N hN⟩
  exact ⟨⟨i, basisTopIndex (bases M O i N hN)
    (macroGridBases_inter (orderedReferenceBasis M O i) N hN) q⟩⟩

def enumeration (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) :
    Index M O N hN ≃ Fin (Fintype.card (Index M O N hN)) := Fintype.equivFin _

def carrier (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) : Set (E d) :=
  simplicialTopCellHull (referenceMesh M O a.1 N hN).complex a.2

theorem carrier_compact (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) :
    IsCompact (carrier M O N hN a) := simplicialTopCellHull_isCompact _ _

theorem carrier_subset (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) :
    carrier M O N hN a ⊆ (M.T a.1).refCell := by
  intro x hx
  rw [← referenceCover M O a.1 N hN]
  exact mem_iUnion.mpr ⟨a.2, hx⟩

def cell (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) : MappedCell d :=
  Host.restrictCell (M.T a.1) (carrier M O N hN a)
    (carrier_compact M O N hN a) (carrier_subset M O N hN a)

def vertices (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) :
    Fin (d+1) → E d := physicalTopCellBasis (referenceMesh M O a.1 N hN).complex a.2

theorem cell_subset (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) :
    (cell M O N hN a).cell ⊆ (M.T a.1).cell := by
  rintro _ ⟨x, hx, rfl⟩
  exact (M.T a.1).mapsForward (carrier_subset M O N hN a hx)

theorem cells_cover (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) :
    closure (D : Set (E d)) = ⋃ a : Index M O N hN, (cell M O N hN a).cell := by
  ext x
  constructor
  · intro hx
    rw [M.cover] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have href := (M.T i).mapsInverse hi
    rw [← referenceCover M O i N hN] at href
    obtain ⟨s, hs⟩ := mem_iUnion.mp href
    exact mem_iUnion.mpr ⟨⟨i, s⟩, (M.T i).inverse x, hs, (M.T i).rightInverse hi⟩
  · intro hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    rw [M.cover]
    exact mem_iUnion.mpr ⟨a.1, cell_subset M O N hN a ha⟩

theorem cells_aeDisjoint (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N) :
    Pairwise (fun a b : Index R.mesh O N hN =>
      AEDisjoint volume (cell R.mesh O N hN a).cell (cell R.mesh O N hN b).cell) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ hne
  by_cases hij : i = j
  · subst j
    have hst : s ≠ t := fun he => hne (by subst t; rfl)
    exact Host.chart_images_aeDisjoint (R.mesh.T i) (R.chartBiLipschitz i)
      (carrier_subset R.mesh O N hN ⟨i, s⟩) (carrier_subset R.mesh O N hN ⟨i, t⟩)
      (boundaryFittedTopCells_aeDisjoint (referenceMesh R.mesh O i N hN) hst)
  · exact measure_mono_null
      (Set.inter_subset_inter (cell_subset R.mesh O N hN ⟨i, s⟩)
        (cell_subset R.mesh O N hN ⟨j, t⟩)) (R.mesh.aeDisjoint hij)

/-- Every field of the actual finite mapped partition is constructed.
The raw chart has the small old-coordinate reference subcell; a separate
affine reparametrization is needed for uniform normalized references. -/
def rawMesh (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N) : MappedMesh D where
  n := Fintype.card (Index R.mesh O N hN)
  nPos := Fintype.card_pos_iff.mpr (index_nonempty R.mesh O N hN)
  bounded := R.mesh.bounded
  T i := cell R.mesh O N hN ((enumeration R.mesh O N hN).symm i)
  vertices i := vertices R.mesh O N hN ((enumeration R.mesh O N hN).symm i)
  independent := fun _ => (physicalTopCellBasis _ _).ind
  refSimplex := by
    intro i
    simp only [cell, Host.restrictCell, vertices, carrier,
      range_physicalTopCellBasis, simplicialTopCellHull]
  interiorsFit := by
    intro i
    exact (interior_mono (cell_subset R.mesh O N hN _)).trans (R.mesh.interiorsFit _)
  interiorsNonempty := by
    intro i
    let a := (enumeration R.mesh O N hN).symm i
    have hne : (interior (carrier R.mesh O N hN a)).Nonempty := by
      simpa only [carrier, affineBasisHull, range_physicalTopCellBasis, simplicialTopCellHull] using
        affineBasisHull_interior_nonempty
          (physicalTopCellBasis (referenceMesh R.mesh O a.1 N hN).complex a.2)
    exact image_interior_nonempty R.mesh R.faceToFace R.boundaryFitted a.1
      (carrier_subset R.mesh O N hN a) hne
  cover := by
    rw [cells_cover R.mesh O N hN]
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨enumeration R.mesh O N hN a, by simpa using ha⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨(enumeration R.mesh O N hN).symm i, hi⟩
  aeDisjoint := by
    intro i j hij
    exact cells_aeDisjoint R O N hN
      (fun h => hij ((enumeration R.mesh O N hN).symm.injective h))

def rawParent (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N)
    (i : Fin (rawMesh R O N hN).n) : Fin R.mesh.n :=
  ((enumeration R.mesh O N hN).symm i).1

theorem raw_referenceInto (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N)
    (i : Fin (rawMesh R O N hN).n) :
    MapsTo (AffineMap.id ℝ (E d)) ((rawMesh R O N hN).T i).refCell
      (R.mesh.T (rawParent R O N hN i)).refCell := carrier_subset R.mesh O N hN _

theorem raw_unchanged (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N)
    (i : Fin (rawMesh R O N hN).n) :
    EqOn ((rawMesh R O N hN).T i).forward
      ((R.mesh.T (rawParent R O N hN i)).forward ∘ AffineMap.id ℝ (E d))
      ((rawMesh R O N hN).T i).refCell := fun _ _ => rfl

def rawSubdivision (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N) (k : ℕ) :
    MappedSubdivision (fun _ => k) R.mesh.T (fun _ => k) (rawMesh R O N hN).T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ (rawParent R O N hN)
    (fun _ => AffineMap.id ℝ (E d)) (raw_referenceInto R O N hN)
    (raw_unchanged R O N hN) (fun _ => le_rfl)

theorem raw_fullSpace_le (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N) (k : ℕ) :
    (R.mesh.pkStage k).V ≤ ((rawMesh R O N hN).pkStage k).V :=
  (rawSubdivision R O N hN k).fullSpace_le D

/-- The actual small cells still use the original charts and therefore
retain their original closed-cell bi-Lipschitz inequalities. -/
theorem raw_biLipschitz (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N)
    (i : Fin (rawMesh R O N hN).n) :
    ClosedCellBiLipschitz ((rawMesh R O N hN).T i)
      (R.chartBound (rawParent R O N hN i)) :=
  Host.restrictCell_biLipschitz _ _
    (carrier_compact R.mesh O N hN ((enumeration R.mesh O N hN).symm i))
    (carrier_subset R.mesh O N hN ((enumeration R.mesh O N hN).symm i))
    (R.chartBiLipschitz _)

end RitzPk.Completion.Geometry.PersistentReference.Grid
