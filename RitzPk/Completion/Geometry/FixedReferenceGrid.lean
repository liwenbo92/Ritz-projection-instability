import RitzPk.Completion.Geometry.FixedChartOrder
import RitzPk.Completion.Geometry.FixedChartBounds
import RitzPk.Geometry.IndexedBasisGeometry
import RitzPk.Geometry.CanonicalDualSobolev
import RitzMain.Geometry.GlobalMacroRefinement

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedGrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set MeasureTheory
open FixedChart
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

local instance gridLabelFintype (N : ℕ) (hN : 0 < N) :
    Fintype (OrderedGridCellLabel d N hN) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

def bases (M : MappedMesh D) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :=
  macroGridBases (orderedReferenceBasis M i) N hN

def referenceDomain (M : MappedMesh D) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    TopologicalSpace.Opens (E d) := basisUnionOpen (bases M i N hN)

def referenceMesh (M : MappedMesh D) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    BoundaryFittedMesh (referenceDomain M i N hN) :=
  basisUnionMesh (bases M i N hN) (macroGridBases_inter (orderedReferenceBasis M i) N hN)

theorem referenceUnion_eq (M : MappedMesh D) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    basisUnion (bases M i N hN) = (M.T i).refCell := by
  change (⋃ q : OrderedGridCellLabel d N hN,
    convexHull ℝ (range (macroGridBases (orderedReferenceBasis M i) N hN q))) = _
  rw [iUnion_macroGridBases_hulls]
  exact orderedReferenceBasis_hull M i

theorem referenceDomain_eq (M : MappedMesh D) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    (referenceDomain M i N hN : Set (E d)) = interior (M.T i).refCell := by
  change interior (basisUnion (bases M i N hN)) = _
  rw [referenceUnion_eq]

theorem referenceClosure_eq (M : MappedMesh D) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    closure (referenceDomain M i N hN : Set (E d)) = (M.T i).refCell := by
  change closure (interior (basisUnion (bases M i N hN))) = _
  rw [basisUnion_regular, referenceUnion_eq]

theorem referenceCover (M : MappedMesh D) (i : Fin M.n) (N : ℕ) (hN : 0 < N) :
    (⋃ s : simplicialTopCells (referenceMesh M i N hN).complex,
      simplicialTopCellHull (referenceMesh M i N hN).complex s) = (M.T i).refCell :=
  (boundaryFittedTopCellUnion_eq_closure (referenceMesh M i N hN)).trans
    (referenceClosure_eq M i N hN)

abbrev Index (M : MappedMesh D) (N : ℕ) (hN : 0 < N) :=
  Σ i : Fin M.n, simplicialTopCells (referenceMesh M i N hN).complex

instance indexFintype (M : MappedMesh D) (N : ℕ) (hN : 0 < N) :
    Fintype (Index M N hN) := by
  letI : ∀ i : Fin M.n, Fintype (simplicialTopCells (referenceMesh M i N hN).complex) :=
    fun i => (simplicialTopCells_finite _ (referenceMesh M i N hN).finite_faces).fintype
  infer_instance

theorem index_nonempty (M : MappedMesh D) (N : ℕ) (hN : 0 < N) :
    Nonempty (Index M N hN) := by
  let i : Fin M.n := ⟨0, M.nPos⟩
  let q : OrderedGridCellLabel d N hN :=
    ⟨(zeroGridBase N hN, Equiv.refl (Fin d)), orderedCellAdmissible_zeroGridBase N hN⟩
  exact ⟨⟨i, basisTopIndex (bases M i N hN)
    (macroGridBases_inter (orderedReferenceBasis M i) N hN) q⟩⟩

def enumeration (M : MappedMesh D) (N : ℕ) (hN : 0 < N) :
    Index M N hN ≃ Fin (Fintype.card (Index M N hN)) := Fintype.equivFin _

def carrier (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) : Set (E d) :=
  simplicialTopCellHull (referenceMesh M a.1 N hN).complex a.2

theorem carrier_compact (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) :
    IsCompact (carrier M N hN a) := simplicialTopCellHull_isCompact _ _

theorem carrier_subset (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) :
    carrier M N hN a ⊆ (M.T a.1).refCell := by
  intro x hx
  rw [← referenceCover M a.1 N hN]
  exact mem_iUnion.mpr ⟨a.2, hx⟩

def cell (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) : MappedCell d :=
  Host.restrictCell (M.T a.1) (carrier M N hN a)
    (carrier_compact M N hN a) (carrier_subset M N hN a)

def vertices (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) :
    Fin (d+1) → E d := physicalTopCellBasis (referenceMesh M a.1 N hN).complex a.2

theorem cell_subset (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) :
    (cell M N hN a).cell ⊆ (M.T a.1).cell := by
  rintro _ ⟨x, hx, rfl⟩
  exact (M.T a.1).mapsForward (carrier_subset M N hN a hx)

theorem cells_cover (M : MappedMesh D) (N : ℕ) (hN : 0 < N) :
    closure (D : Set (E d)) = ⋃ a : Index M N hN, (cell M N hN a).cell := by
  ext x
  constructor
  · intro hx
    rw [M.cover] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have href := (M.T i).mapsInverse hi
    rw [← referenceCover M i N hN] at href
    obtain ⟨s, hs⟩ := mem_iUnion.mp href
    exact mem_iUnion.mpr ⟨⟨i, s⟩, (M.T i).inverse x, hs, (M.T i).rightInverse hi⟩
  · intro hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    rw [M.cover]
    exact mem_iUnion.mpr ⟨a.1, cell_subset M N hN a ha⟩

theorem cells_aeDisjoint (R : FixedRealization D) (N : ℕ) (hN : 0 < N) :
    Pairwise (fun a b : Index R.mesh N hN =>
      AEDisjoint volume (cell R.mesh N hN a).cell (cell R.mesh N hN b).cell) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ hne
  by_cases hij : i = j
  · subst j
    have hst : s ≠ t := fun he => hne (by subst t; rfl)
    exact Host.chart_images_aeDisjoint (R.mesh.T i) (R.chartBiLipschitz i)
      (carrier_subset R.mesh N hN ⟨i, s⟩) (carrier_subset R.mesh N hN ⟨i, t⟩)
      (boundaryFittedTopCells_aeDisjoint (referenceMesh R.mesh i N hN) hst)
  · exact measure_mono_null
      (Set.inter_subset_inter (cell_subset R.mesh N hN ⟨i, s⟩)
        (cell_subset R.mesh N hN ⟨j, t⟩)) (R.mesh.aeDisjoint hij)

/-- Every field of the actual finite mapped partition is constructed.
The raw chart has the small old-coordinate reference subcell; a separate
affine reparametrization is needed for uniform normalized references. -/
def rawMesh (R : FixedRealization D) (N : ℕ) (hN : 0 < N) : MappedMesh D where
  n := Fintype.card (Index R.mesh N hN)
  nPos := Fintype.card_pos_iff.mpr (index_nonempty R.mesh N hN)
  bounded := R.mesh.bounded
  T i := cell R.mesh N hN ((enumeration R.mesh N hN).symm i)
  vertices i := vertices R.mesh N hN ((enumeration R.mesh N hN).symm i)
  independent := fun _ => (physicalTopCellBasis _ _).ind
  refSimplex := by
    intro i
    simp only [cell, Host.restrictCell, vertices, carrier,
      range_physicalTopCellBasis, simplicialTopCellHull]
  interiorsFit := by
    intro i
    exact (interior_mono (cell_subset R.mesh N hN _)).trans (R.mesh.interiorsFit _)
  interiorsNonempty := by
    intro i
    let a := (enumeration R.mesh N hN).symm i
    have hne : (interior (carrier R.mesh N hN a)).Nonempty := by
      simpa only [carrier, affineBasisHull, range_physicalTopCellBasis, simplicialTopCellHull] using
        affineBasisHull_interior_nonempty
          (physicalTopCellBasis (referenceMesh R.mesh a.1 N hN).complex a.2)
    exact image_interior_nonempty R.mesh R.faceToFace R.boundaryFitted a.1
      (carrier_subset R.mesh N hN a) hne
  cover := by
    rw [cells_cover R.mesh N hN]
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨enumeration R.mesh N hN a, by simpa using ha⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨(enumeration R.mesh N hN).symm i, hi⟩
  aeDisjoint := by
    intro i j hij
    exact cells_aeDisjoint R N hN
      (fun h => hij ((enumeration R.mesh N hN).symm.injective h))

def rawParent (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin (rawMesh R N hN).n) : Fin R.mesh.n :=
  ((enumeration R.mesh N hN).symm i).1

theorem raw_referenceInto (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin (rawMesh R N hN).n) :
    MapsTo (AffineMap.id ℝ (E d)) ((rawMesh R N hN).T i).refCell
      (R.mesh.T (rawParent R N hN i)).refCell := carrier_subset R.mesh N hN _

theorem raw_unchanged (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin (rawMesh R N hN).n) :
    EqOn ((rawMesh R N hN).T i).forward
      ((R.mesh.T (rawParent R N hN i)).forward ∘ AffineMap.id ℝ (E d))
      ((rawMesh R N hN).T i).refCell := fun _ _ => rfl

def rawSubdivision (R : FixedRealization D) (N : ℕ) (hN : 0 < N) (k : ℕ) :
    MappedSubdivision (fun _ => k) R.mesh.T (fun _ => k) (rawMesh R N hN).T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ (rawParent R N hN)
    (fun _ => AffineMap.id ℝ (E d)) (raw_referenceInto R N hN)
    (raw_unchanged R N hN) (fun _ => le_rfl)

theorem raw_fullSpace_le (R : FixedRealization D) (N : ℕ) (hN : 0 < N) (k : ℕ) :
    (R.mesh.pkStage k).V ≤ ((rawMesh R N hN).pkStage k).V :=
  (rawSubdivision R N hN k).fullSpace_le D

/-- The actual small cells still use the original charts and therefore
retain their original closed-cell bi-Lipschitz inequalities. -/
theorem raw_biLipschitz (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin (rawMesh R N hN).n) :
    ClosedCellBiLipschitz ((rawMesh R N hN).T i)
      (R.chartBound (rawParent R N hN i)) :=
  Host.restrictCell_biLipschitz _ _
    (carrier_compact R.mesh N hN ((enumeration R.mesh N hN).symm i))
    (carrier_subset R.mesh N hN ((enumeration R.mesh N hN).symm i))
    (R.chartBiLipschitz _)

end RitzPk.Completion.Geometry.FixedGrid
