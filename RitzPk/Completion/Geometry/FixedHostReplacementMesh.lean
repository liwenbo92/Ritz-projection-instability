import RitzPk.Completion.Geometry.FixedChartBounds
import RitzPk.Completion.Geometry.HostChartTransport
import RitzPk.Geometry.CanonicalDualSobolev
import RitzMain.Realization.PhysicalNodalGluing

/-!
# Literal exterior retention around a nonlinear reference filling

The original realization and selected host are fixed. An actual fitted
triangulation of the host's original reference simplex is mapped by that
same host chart, while every other MappedCell is retained literally.
The resulting mesh has the exact original domain, finite cover and AE
partition. Complete exterior and parent-map identities are constructed;
cross faces, whole outer facets and extrema are separate subsequent
geometric claims. No host certificate or replacement record is assumed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

def referenceOpen (M : MappedMesh D) (host : Fin M.n) : TopologicalSpace.Opens (E d) :=
  ⟨interior (M.T host).refCell,isOpen_interior⟩

theorem referenceOpen_nonempty (M : MappedMesh D) (host : Fin M.n) :
    (referenceOpen M host : Set (E d)).Nonempty := by
  change (interior (M.T host).refCell).Nonempty
  rw [← FixedChart.referenceBasis_hull]
  exact affineBasisHull_interior_nonempty (FixedChart.referenceBasis M host)

theorem referenceOpen_closure (M : MappedMesh D) (host : Fin M.n) :
    closure (referenceOpen M host : Set (E d))=(M.T host).refCell := by
  change closure (interior (M.T host).refCell)=(M.T host).refCell
  apply Set.Subset.antisymm
  · exact (closure_mono interior_subset).trans_eq (Host.chart_ref_compact (M.T host)).isClosed.closure_eq
  · rw [← FixedChart.referenceBasis_hull]
    exact affineBasisHull_subset_closure_interior (FixedChart.referenceBasis M host)

abbrev outsideCells (M : MappedMesh D) (host : Fin M.n) := {i : Fin M.n // i≠host}

section Mesh
variable (R : FixedRealization D) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (referenceOpen R.mesh host))

abbrev Index := outsideCells R.mesh host ⊕ simplicialTopCells N.complex

instance indexFintype : Fintype (Index R host N) := by
  letI : Fintype (simplicialTopCells N.complex) :=
    (simplicialTopCells_finite _ N.finite_faces).fintype
  infer_instance

def enumeration : Index R host N ≃ Fin (Fintype.card (Index R host N)) :=
  Fintype.equivFin _

theorem referenceCarrier_subset (s : simplicialTopCells N.complex) :
    simplicialTopCellHull N.complex s ⊆ (R.mesh.T host).refCell := by
  rw [← referenceOpen_closure R.mesh host,← N.carrier_eq]
  exact N.complex.convexHull_subset_space s.property.1

def insertedCell (s : simplicialTopCells N.complex) : MappedCell d :=
  Host.restrictCell (R.mesh.T host) (simplicialTopCellHull N.complex s)
    (simplicialTopCellHull_isCompact _ _) (referenceCarrier_subset R host N s)

theorem insertedCell_subset (s : simplicialTopCells N.complex) :
    (insertedCell R host N s).cell ⊆ (R.mesh.T host).cell := by
  rintro _ ⟨x,hx,rfl⟩
  exact (R.mesh.T host).mapsForward (referenceCarrier_subset R host N s hx)

def cell : Index R host N → MappedCell d
  | .inl i => R.mesh.T i.val
  | .inr s => insertedCell R host N s

def vertices : Index R host N → Fin (d+1) → E d
  | .inl i => R.mesh.vertices i.val
  | .inr s => physicalTopCellBasis N.complex s

theorem index_nonempty : Nonempty (Index R host N) := by
  obtain ⟨x,hx⟩ := referenceOpen_nonempty R.mesh host
  obtain ⟨s,_⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover _ N.complex N.finite_faces N.carrier_eq hx)
  exact ⟨Sum.inr s⟩

theorem insertedCell_cover :
    (R.mesh.T host).cell=⋃ s : simplicialTopCells N.complex, (insertedCell R host N s).cell := by
  have href : (⋃ s : simplicialTopCells N.complex, simplicialTopCellHull N.complex s)=
      (R.mesh.T host).refCell :=
    (boundaryFittedTopCellUnion_eq_closure N).trans (referenceOpen_closure R.mesh host)
  rw [← FixedChart.forward_image R.mesh host,← href,Set.image_iUnion]
  rfl

theorem cell_cover : closure (D : Set (E d))=⋃ i : Index R host N, (cell R host N i).cell := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (R.mesh.cover ▸ hx)
    by_cases he : i=host
    · subst i
      rw [insertedCell_cover R host N] at hi
      obtain ⟨s,hs⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨Sum.inr s,hs⟩
    · exact mem_iUnion.mpr ⟨Sum.inl ⟨i,he⟩,hi⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [R.mesh.cover]
    cases i with
    | inl i => exact mem_iUnion.mpr ⟨i.val,hi⟩
    | inr s => exact mem_iUnion.mpr ⟨host,insertedCell_subset R host N s hi⟩

theorem cell_aeDisjoint : Pairwise (fun i j : Index R host N =>
    AEDisjoint volume (cell R host N i).cell (cell R host N j).cell) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact R.mesh.aeDisjoint (by
        intro h
        exact hij (congrArg Sum.inl (Subtype.ext h)))
    | inr s =>
      change volume ((R.mesh.T i.val).cell ∩ (insertedCell R host N s).cell)=0
      exact measure_mono_null
        (Set.inter_subset_inter_right _ (insertedCell_subset R host N s))
        (R.mesh.aeDisjoint i.property)
  | inr s =>
    cases j with
    | inl i =>
      change volume ((insertedCell R host N s).cell ∩ (R.mesh.T i.val).cell)=0
      exact measure_mono_null
        (Set.inter_subset_inter_left _ (insertedCell_subset R host N s))
        (R.mesh.aeDisjoint i.property.symm)
    | inr t =>
      exact Host.chart_images_aeDisjoint (R.mesh.T host) (R.chartBiLipschitz host)
        (referenceCarrier_subset R host N s) (referenceCarrier_subset R host N t)
        (boundaryFittedTopCells_aeDisjoint N (fun h => hij (congrArg Sum.inr h)))

/-- The exact old domain and all literal old exterior MappedCell records
are retained. New host cells use the original forward and inverse maps. -/
def mesh : MappedMesh D where
  n := Fintype.card (Index R host N)
  nPos := Fintype.card_pos_iff.mpr (index_nonempty R host N)
  bounded := R.mesh.bounded
  T i := cell R host N ((enumeration R host N).symm i)
  vertices i := vertices R host N ((enumeration R host N).symm i)
  independent := by
    intro i
    cases he : (enumeration R host N).symm i with
    | inl j => simpa only [he,vertices] using R.mesh.independent j.val
    | inr s => simpa only [he,vertices] using (physicalTopCellBasis N.complex s).ind
  refSimplex := by
    intro i
    cases he : (enumeration R host N).symm i with
    | inl j => simpa only [he,cell,vertices] using R.mesh.refSimplex j.val
    | inr s => simp only [he,cell,vertices,insertedCell,Host.restrictCell,
        range_physicalTopCellBasis,simplicialTopCellHull]
  interiorsFit := by
    intro i
    cases he : (enumeration R host N).symm i with
    | inl j => simpa only [he,cell] using R.mesh.interiorsFit j.val
    | inr s =>
      simpa only [he,cell] using
        (interior_mono (insertedCell_subset R host N s)).trans (R.mesh.interiorsFit host)
  interiorsNonempty := by
    intro i
    cases he : (enumeration R host N).symm i with
    | inl j => simpa only [he,cell] using R.mesh.interiorsNonempty j.val
    | inr s =>
      have hne : (interior (simplicialTopCellHull N.complex s)).Nonempty := by
        simpa only [affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using
          affineBasisHull_interior_nonempty (physicalTopCellBasis N.complex s)
      simpa only [he,cell,insertedCell,Host.restrictCell] using
        FixedChart.image_interior_nonempty R.mesh R.faceToFace R.boundaryFitted host
          (referenceCarrier_subset R host N s) hne
  cover := by
    rw [cell_cover R host N]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨enumeration R host N i,by simpa using hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨(enumeration R host N).symm i,hi⟩
  aeDisjoint := by
    intro i j hij
    exact cell_aeDisjoint R host N
      (fun h => hij ((enumeration R host N).symm.injective h))

def exteriorIndex (i : Fin R.mesh.n) (hi : i≠host) : Fin (mesh R host N).n :=
  enumeration R host N (Sum.inl ⟨i,hi⟩)

def insertedIndex (s : simplicialTopCells N.complex) : Fin (mesh R host N).n :=
  enumeration R host N (Sum.inr s)

@[simp] theorem exterior_cell (i : Fin R.mesh.n) (hi : i≠host) :
    (mesh R host N).T (exteriorIndex R host N i hi)=R.mesh.T i := by
  simp only [mesh,exteriorIndex,Equiv.symm_apply_apply,cell]

@[simp] theorem inserted_cell (s : simplicialTopCells N.complex) :
    (mesh R host N).T (insertedIndex R host N s)=insertedCell R host N s := by
  simp only [mesh,insertedIndex,Equiv.symm_apply_apply,cell]

theorem index_cases (j : Fin (mesh R host N).n) :
    (∃ i, ∃ hi : i≠host,j=exteriorIndex R host N i hi) ∨
      ∃ s,j=insertedIndex R host N s := by
  cases he : (enumeration R host N).symm j with
  | inl i =>
    exact Or.inl ⟨i.val,i.property,by
      simpa only [exteriorIndex,Equiv.apply_symm_apply] using! congrArg (enumeration R host N) he⟩
  | inr s =>
    exact Or.inr ⟨s,by
      simpa only [insertedIndex,Equiv.apply_symm_apply] using! congrArg (enumeration R host N) he⟩

def parent (j : Fin (mesh R host N).n) : Fin R.mesh.n :=
  match (enumeration R host N).symm j with
  | .inl i => i.val
  | .inr _ => host

@[simp] theorem parent_exterior (i : Fin R.mesh.n) (hi : i≠host) :
    parent R host N (exteriorIndex R host N i hi)=i := by
  simp only [parent,exteriorIndex,Equiv.symm_apply_apply]

@[simp] theorem parent_inserted (s : simplicialTopCells N.complex) :
    parent R host N (insertedIndex R host N s)=host := by
  simp only [parent,insertedIndex,Equiv.symm_apply_apply]

def reference (_j : Fin (mesh R host N).n) : E d →ᵃ[ℝ] E d := AffineMap.id ℝ (E d)

theorem reference_into (j : Fin (mesh R host N).n) :
    MapsTo (reference R host N j) ((mesh R host N).T j).refCell
      (R.mesh.T (parent R host N j)).refCell := by
  rcases index_cases R host N j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · simpa only [exterior_cell,parent_exterior,reference,AffineMap.id_apply] using!
      (Set.Subset.refl (R.mesh.T i).refCell)
  · simpa only [inserted_cell,parent_inserted,reference,AffineMap.id_apply,
      insertedCell,Host.restrictCell] using! referenceCarrier_subset R host N s

theorem unchanged (j : Fin (mesh R host N).n) :
    EqOn ((mesh R host N).T j).forward
      ((R.mesh.T (parent R host N j)).forward ∘ reference R host N j)
      ((mesh R host N).T j).refCell := by
  rcases index_cases R host N j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · rw [exterior_cell,parent_exterior]
    exact fun _ _ => rfl
  · rw [inserted_cell,parent_inserted]
    exact fun _ _ => rfl

theorem everyExterior : ∀ i, i≠host → ∃ j,(mesh R host N).T j=R.mesh.T i :=
  fun i hi => ⟨exteriorIndex R host N i hi,exterior_cell R host N i hi⟩

theorem noExtraExterior : ∀ j, parent R host N j≠host →
    (mesh R host N).T j=R.mesh.T (parent R host N j) := by
  intro j hj
  rcases index_cases R host N j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · rw [exterior_cell,parent_exterior]
  · exact (hj (parent_inserted R host N s)).elim

theorem cell_subset_parent (j : Fin (mesh R host N).n) :
    ((mesh R host N).T j).cell⊆(R.mesh.T (parent R host N j)).cell :=
  cell_subset_of_unchanged_map _ _ _ (reference_into R host N j) (unchanged R host N j)

def subdivision (k : ℕ) : MappedSubdivision (fun _=>k) R.mesh.T
    (fun _=>k) (mesh R host N).T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ (parent R host N) (reference R host N)
    (reference_into R host N) (unchanged R host N) (fun _=>le_rfl)

theorem fullSpace_le (k : ℕ) : (R.mesh.pkStage k).V≤((mesh R host N).pkStage k).V :=
  (subdivision R host N k).fullSpace_le D

end Mesh
end RitzPk.Completion.Geometry.FixedHost
