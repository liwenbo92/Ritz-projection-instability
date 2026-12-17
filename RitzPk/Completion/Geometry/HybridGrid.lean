import RitzPk.Completion.Geometry.PersistentReferenceGrid
import RitzMain.Geometry.SimplexFillingPurity

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference.Hybrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set MeasureTheory
open FixedChart (image_interior_nonempty)
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The trace test concerns faces *of the complex* carried by a proper
face of the original chart. It does not test an arbitrary collection of
vertices drawn from the boundary. -/
structure Filling (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) where
  complex : Fin M.n → _root_.Geometry.SimplicialComplex ℝ (E d)
  finite : ∀ i, (complex i).faces.Finite
  space : ∀ i, (complex i).space = (M.T i).refCell
  trace : ∀ i (s : Finset (Fin (d+1))), s ≠ Finset.univ →
    ∀ u ∈ (complex i).faces, (u : Set (E d)) ⊆ M.referenceFace i s →
      u ∈ (macroGridComplex (orderedReferenceBasis M O i) N hN).faces

namespace Filling

/-- Replace the triangulation in one chart, leaving the actual ordered
grid at the given resolution in every other chart. -/
def single (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N)
    (host : Fin M.n) (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hf : K.faces.Finite) (hK : K.space = (M.T host).refCell)
    (ht : ∀ s : Finset (Fin (d+1)), s ≠ Finset.univ →
      ∀ u ∈ K.faces, (u : Set (E d)) ⊆ M.referenceFace host s →
        u ∈ (macroGridComplex (orderedReferenceBasis M O host) N hN).faces) :
    Filling M O N hN where
  complex i := if i = host then K else macroGridComplex (orderedReferenceBasis M O i) N hN
  finite := by
    intro i
    by_cases hi : i = host
    · rw [if_pos hi]
      exact hf
    · rw [if_neg hi]
      exact macroGridComplex_finite_faces _ _ _
  space := by
    intro i
    by_cases hi : i = host
    · subst i
      rw [if_pos rfl]
      exact hK
    · rw [if_neg hi, macroGridComplex_space]
      exact orderedReferenceBasis_hull M O i
  trace := by
    intro i s hs
    by_cases hi : i = host
    · subst i
      rw [if_pos rfl]
      exact ht s hs
    · rw [if_neg hi]
      exact fun _ hu _ => hu

variable (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N)
    (host : Fin M.n) (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hf : K.faces.Finite) (hK : K.space = (M.T host).refCell)
    (ht : ∀ s : Finset (Fin (d+1)), s ≠ Finset.univ →
      ∀ u ∈ K.faces, (u : Set (E d)) ⊆ M.referenceFace host s →
        u ∈ (macroGridComplex (orderedReferenceBasis M O host) N hN).faces)

@[simp] theorem single_host :
    (single M O N hN host K hf hK ht).complex host = K := by
  simp [single]

theorem single_other (i : Fin M.n) (hi : i ≠ host) :
    (single M O N hN host K hf hK ht).complex i =
      macroGridComplex (orderedReferenceBasis M O i) N hN := by
  simp only [single, if_neg hi]

end Filling

variable {N : ℕ} {hN : 0 < N}
section Mixed
variable {M : MappedMesh D} {O : PersistentReference.Order M}

theorem referenceCover (G : Filling M O N hN) (i : Fin M.n) :
    (⋃ s : simplicialTopCells (G.complex i), simplicialTopCellHull (G.complex i) s) =
      (M.T i).refCell := by
  have hs : (G.complex i).space = convexHull ℝ (range (orderedReferenceBasis M O i)) :=
    (G.space i).trans (orderedReferenceBasis_hull M O i).symm
  have hcov := simplex_filling_space_eq_union_full_faces (orderedReferenceBasis M O i)
    (G.complex i) (G.finite i) hs
  rw [G.space] at hcov
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s,hx⟩ := mem_iUnion.mp hx
    rw [← G.space i]
    exact (G.complex i).convexHull_subset_space s.property.1 hx
  · intro x hx
    rw [hcov] at hx
    obtain ⟨s,hs',hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨⟨s,hs'⟩,hx⟩

abbrev Index (G : Filling M O N hN) := Σ i : Fin M.n, simplicialTopCells (G.complex i)

instance indexFintype (G : Filling M O N hN) : Fintype (Index G) := by
  letI : ∀ i : Fin M.n, Fintype (simplicialTopCells (G.complex i)) :=
    fun i => (simplicialTopCells_finite _ (G.finite i)).fintype
  infer_instance

theorem index_nonempty (G : Filling M O N hN) : Nonempty (Index G) := by
  let i : Fin M.n := ⟨0, M.nPos⟩
  have hx : M.vertices i 0 ∈ (M.T i).refCell := by
    rw [M.refSimplex]
    exact subset_convexHull ℝ _ (mem_range_self _)
  rw [← referenceCover G i] at hx
  obtain ⟨s,_⟩ := mem_iUnion.mp hx
  exact ⟨⟨i,s⟩⟩

def enumeration (G : Filling M O N hN) :
    Index G ≃ Fin (Fintype.card (Index G)) := Fintype.equivFin _

def carrier (G : Filling M O N hN) (a : Index G) : Set (E d) :=
  simplicialTopCellHull (G.complex a.1) a.2

theorem carrier_compact (G : Filling M O N hN) (a : Index G) :
    IsCompact (carrier G a) := simplicialTopCellHull_isCompact _ _

theorem carrier_subset (G : Filling M O N hN) (a : Index G) :
    carrier G a ⊆ (M.T a.1).refCell := by
  rw [← G.space a.1]
  exact (G.complex a.1).convexHull_subset_space a.2.property.1

def cell (G : Filling M O N hN) (a : Index G) : MappedCell d :=
  Host.restrictCell (M.T a.1) (carrier G a)
    (carrier_compact G a) (carrier_subset G a)

def vertices (G : Filling M O N hN) (a : Index G) :
    Fin (d+1) → E d := physicalTopCellBasis (G.complex a.1) a.2

theorem cell_subset (G : Filling M O N hN) (a : Index G) :
    (cell G a).cell ⊆ (M.T a.1).cell := by
  rintro _ ⟨x, hx, rfl⟩
  exact (M.T a.1).mapsForward (carrier_subset G a hx)

theorem cells_cover (G : Filling M O N hN) :
    closure (D : Set (E d)) = ⋃ a : Index G, (cell G a).cell := by
  ext x
  constructor
  · intro hx
    rw [M.cover] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have href := (M.T i).mapsInverse hi
    rw [← referenceCover G i] at href
    obtain ⟨s, hs⟩ := mem_iUnion.mp href
    exact mem_iUnion.mpr ⟨⟨i, s⟩, (M.T i).inverse x, hs, (M.T i).rightInverse hi⟩
  · intro hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    rw [M.cover]
    exact mem_iUnion.mpr ⟨a.1, cell_subset G a ha⟩

theorem reference_aeDisjoint (G : Filling M O N hN) (i : Fin M.n) :
    Pairwise (fun s t : simplicialTopCells (G.complex i) => AEDisjoint volume
      (simplicialTopCellHull (G.complex i) s) (simplicialTopCellHull (G.complex i) t)) := by
  intro s t hst
  have hHull (a : simplicialTopCells (G.complex i)) :
      affineBasisHull (physicalTopCellBasis (G.complex i) a) = simplicialTopCellHull (G.complex i) a := by
    simp only [affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull]
  rw [← hHull s,← hHull t]
  apply affineBasisHulls_aedisjoint_of_common_face
    (physicalTopCellBasis (G.complex i) s) (physicalTopCellBasis (G.complex i) t)
  · rw [hHull s,hHull t,range_physicalTopCellBasis,range_physicalTopCellBasis]
    simpa only [simplicialTopCellHull,Finset.coe_inter] using
      (G.complex i).convexHull_inter_convexHull s.property.1 t.property.1
  · intro he
    apply hst
    apply Subtype.ext
    apply Finset.coe_injective
    simpa only [range_physicalTopCellBasis] using he

theorem cells_aeDisjoint (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN) :
    Pairwise (fun a b : Index G =>
      AEDisjoint volume (cell G a).cell (cell G b).cell) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ hne
  by_cases hij : i = j
  · subst j
    have hst : s ≠ t := fun he => hne (by subst t; rfl)
    exact Host.chart_images_aeDisjoint (R.mesh.T i) (R.chartBiLipschitz i)
      (carrier_subset G ⟨i, s⟩) (carrier_subset G ⟨i, t⟩)
      (reference_aeDisjoint G i hst)
  · apply measure_mono_null _ (R.mesh.aeDisjoint hij)
    intro x hx
    exact ⟨cell_subset G ⟨i, s⟩ hx.1,cell_subset G ⟨j, t⟩ hx.2⟩

/-- Every field of the actual finite mapped partition is constructed.
The raw chart has the small old-coordinate reference subcell; a separate
affine reparametrization is needed for uniform normalized references. -/
def rawMesh (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN) : MappedMesh D where
  n := Fintype.card (Index G)
  nPos := Fintype.card_pos_iff.mpr (index_nonempty G)
  bounded := R.mesh.bounded
  T i := cell G ((enumeration G).symm i)
  vertices i := vertices G ((enumeration G).symm i)
  independent := by
    intro i
    let a := (enumeration G).symm i
    exact (physicalTopCellBasis (G.complex a.1) a.2).ind
  refSimplex := by
    intro i
    simp only [cell, Host.restrictCell, vertices, carrier,
      range_physicalTopCellBasis, simplicialTopCellHull]
  interiorsFit := by
    intro i
    exact (interior_mono (cell_subset G _)).trans (R.mesh.interiorsFit _)
  interiorsNonempty := by
    intro i
    let a := (enumeration G).symm i
    have hne : (interior (carrier G a)).Nonempty := by
      simpa only [carrier, affineBasisHull, range_physicalTopCellBasis, simplicialTopCellHull] using
        affineBasisHull_interior_nonempty
          (physicalTopCellBasis (G.complex a.1) a.2)
    exact image_interior_nonempty R.mesh R.faceToFace R.boundaryFitted a.1
      (carrier_subset G a) hne
  cover := by
    rw [cells_cover G]
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨enumeration G a, by simpa using ha⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨(enumeration G).symm i, hi⟩
  aeDisjoint := by
    intro i j hij
    exact cells_aeDisjoint R G
      (fun h => hij ((enumeration G).symm.injective h))

def rawParent (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN)
    (i : Fin (rawMesh R G).n) : Fin R.mesh.n :=
  ((enumeration G).symm i).1

theorem raw_referenceInto (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN)
    (i : Fin (rawMesh R G).n) :
    MapsTo (AffineMap.id ℝ (E d)) ((rawMesh R G).T i).refCell
      (R.mesh.T (rawParent R G i)).refCell := carrier_subset G _

theorem raw_unchanged (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN)
    (i : Fin (rawMesh R G).n) :
    EqOn ((rawMesh R G).T i).forward
      ((R.mesh.T (rawParent R G i)).forward ∘ AffineMap.id ℝ (E d))
      ((rawMesh R G).T i).refCell := fun _ _ => rfl

def rawSubdivision (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN) (k : ℕ) :
    MappedSubdivision (fun _ => k) R.mesh.T (fun _ => k) (rawMesh R G).T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ (rawParent R G)
    (fun _ => AffineMap.id ℝ (E d)) (raw_referenceInto R G)
    (raw_unchanged R G) (fun _ => le_rfl)

theorem raw_fullSpace_le (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN) (k : ℕ) :
    (R.mesh.pkStage k).V ≤ ((rawMesh R G).pkStage k).V :=
  (rawSubdivision R G k).fullSpace_le D

/-- The actual small cells still use the original charts and therefore
retain their original closed-cell bi-Lipschitz inequalities. -/
theorem raw_biLipschitz (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN)
    (i : Fin (rawMesh R G).n) :
    ClosedCellBiLipschitz ((rawMesh R G).T i)
      (R.chartBound (rawParent R G i)) :=
  Host.restrictCell_biLipschitz _ _ (carrier_compact G ((enumeration G).symm i))
    (carrier_subset G ((enumeration G).symm i)) (R.chartBiLipschitz _)

def fineBasis (G : Filling M O N hN) (a : Index G) :
    AffineBasis (Fin (d+1)) ℝ (E d) :=
  physicalTopCellBasis (G.complex a.1) a.2

theorem fineBasis_hull (G : Filling M O N hN) (a : Index G) :
    affineBasisHull (fineBasis G a) = carrier G a := by
  simp only [fineBasis, affineBasisHull, carrier,
    range_physicalTopCellBasis, simplicialTopCellHull]

theorem fineBasis_range_subset (G : Filling M O N hN) (a : Index G) :
    range (fineBasis G a) ⊆ (M.T a.1).refCell := by
  intro x hx
  apply carrier_subset G a
  rw [← fineBasis_hull]
  exact subset_convexHull ℝ _ hx

/-- Transport a top cell along equality of the actual finite complexes,
without changing either its vertex set or its parent. -/
def indexOf (G : Filling M O N hN) (i : Fin M.n)
    {K : _root_.Geometry.SimplicialComplex ℝ (E d)} (he : G.complex i = K)
    (t : simplicialTopCells K) : Index G :=
  ⟨i, ⟨t.val, by rw [he]; exact t.property⟩⟩

theorem fineBasis_range (G : Filling M O N hN) (a : Index G) :
    range (fineBasis G a) = (a.2.val : Set (E d)) :=
  range_physicalTopCellBasis _ _

theorem exterior_label (G : Filling M O N hN) (a : Index G)
    (he : G.complex a.1 = macroGridComplex (orderedReferenceBasis M O a.1) N hN) :
    ∃ q : OrderedGridCellLabel d N hN, range (fineBasis G a) =
      range (macroGridBases (orderedReferenceBasis M O a.1) N hN q) := by
  let b := orderedReferenceBasis M O a.1
  have h : a.2.val ∈ (macroGridComplex b N hN).faces := by
    have hfaces := congrArg (fun C : _root_.Geometry.SimplicialComplex ℝ (E d) => C.faces) he
    exact hfaces.subset a.2.property.1
  obtain ⟨_,q,hq⟩ := (simplicialComplexFromBases_mem_faces (macroGridBases b N hN)
    (macroGridBases_inter b N hN) _).mp h
  have hs : a.2.val ⊆ basisCellVertices (macroGridBases b N hN q) := by
    intro x hx
    change x ∈ (basisCellVertices (macroGridBases b N hN q) : Set (E d))
    rw [coe_basisCellVertices]
    exact hq hx
  have hv := Finset.eq_of_subset_of_card_le hs (by rw [basisCell_card, a.2.property.2])
  refine ⟨q, ?_⟩
  rw [fineBasis_range, hv, coe_basisCellVertices]

end Mixed

section Raw
variable (R : FixedRealization D) {O : PersistentReference.Order R.mesh}
    (G : Filling R.mesh O N hN)

@[simp] theorem raw_parent (a : Index G) :
    rawParent R G (enumeration G a) = a.1 :=
  congrArg Sigma.fst ((enumeration G).symm_apply_apply a)

@[simp] theorem raw_cell (a : Index G) :
    (rawMesh R G).T (enumeration G a) = cell G a :=
  congrArg (cell G) ((enumeration G).symm_apply_apply a)

@[simp] theorem raw_vertices (a : Index G) :
    (rawMesh R G).vertices (enumeration G a) = vertices G a :=
  congrArg (vertices G) ((enumeration G).symm_apply_apply a)

theorem raw_range (a : Index G) :
    range ((rawMesh R G).vertices (enumeration G a)) = (a.2.val : Set (E d)) := by
  rw [raw_vertices]
  exact fineBasis_range G a

theorem raw_carrier (a : Index G) :
    ((rawMesh R G).T (enumeration G a)).refCell = carrier G a := by
  rw [raw_cell] <;> rfl

theorem raw_physical (a : Index G) :
    ((rawMesh R G).T (enumeration G a)).cell =
      (R.mesh.T a.1).forward '' carrier G a := by
  rw [raw_cell] <;> rfl

end Raw

end RitzPk.Completion.Geometry.PersistentReference.Hybrid
