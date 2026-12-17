import RitzPk.Completion.Public.AvailableHostGeometry
import RitzPk.Analysis.MappedRefinement

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.AvailableHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open scoped Classical ENNReal

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- Identity physical reference coordinates on one actual full simplex. -/
def identitySimplexCell (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (s : simplicialTopCells R) : MappedCell d where
  cell := simplicialTopCellHull R s
  compactCell := simplicialTopCellHull_isCompact R s
  refCell := simplicialTopCellHull R s
  boundedRef := simplicialTopCellHull_isBounded R s
  forward := id
  inverse := id
  mapsForward := fun _ hx => hx
  mapsInverse := fun _ hx => hx
  leftInverse := fun _ _ => rfl
  rightInverse := fun _ _ => rfl
  forwardCont := continuous_id.continuousOn
  inverseCont := continuous_id.continuousOn
  inverseMeasurable := measurable_id

section Mixed
variable (M : MappedMesh D) (host : Fin M.n)
  (N : BoundaryFittedMesh (hostOpen M host))

abbrev MixedIndex := {i : Fin M.n // i≠host} ⊕ simplicialTopCells N.complex

instance mixedIndexFintype : Fintype (MixedIndex M host N) := by
  letI : Fintype (simplicialTopCells N.complex) :=
    (simplicialTopCells_finite _ N.finite_faces).fintype
  infer_instance

def mixedEnumeration : MixedIndex M host N ≃ Fin (Fintype.card (MixedIndex M host N)) :=
  Fintype.equivFin (MixedIndex M host N)

def mixedCell : MixedIndex M host N → MappedCell d
  | .inl i => M.T i.val
  | .inr s => identitySimplexCell N.complex s

def mixedVertices : MixedIndex M host N → Fin (d+1) → E d
  | .inl i => M.vertices i.val
  | .inr s => physicalTopCellBasis N.complex s

theorem fillingCell_subset_host (haffine : M.WholeMapAffine host)
    (s : simplicialTopCells N.complex) :
    simplicialTopCellHull N.complex s ⊆ (M.T host).cell := by
  rw [← hostOpen_closure M host haffine,← N.carrier_eq]
  exact N.complex.convexHull_subset_space s.property.1

theorem mixedIndex_nonempty : Nonempty (MixedIndex M host N) := by
  obtain ⟨x,hx⟩ := M.interiorsNonempty host
  obtain ⟨s,_⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover (hostOpen M host) N.complex
      N.finite_faces N.carrier_eq hx)
  exact ⟨Sum.inr s⟩

theorem mixedCell_cover (haffine : M.WholeMapAffine host) :
    closure (D : Set (E d))=⋃ i : MixedIndex M host N, (mixedCell M host N i).cell := by
  have hN : (⋃ s : simplicialTopCells N.complex, simplicialTopCellHull N.complex s)=
      (M.T host).cell :=
    (boundaryFittedTopCellUnion_eq_closure N).trans (hostOpen_closure M host haffine)
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (M.cover ▸ hx)
    by_cases he : i=host
    · subst i
      obtain ⟨s,hs⟩ := mem_iUnion.mp (hN.symm ▸ hi)
      exact mem_iUnion.mpr ⟨Sum.inr s,hs⟩
    · exact mem_iUnion.mpr ⟨Sum.inl ⟨i,he⟩,hi⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [M.cover]
    cases i with
    | inl i => exact mem_iUnion.mpr ⟨i.val,hi⟩
    | inr s => exact mem_iUnion.mpr ⟨host,fillingCell_subset_host M host N haffine s hi⟩

theorem mixedCell_aeDisjoint (haffine : M.WholeMapAffine host) :
    Pairwise (fun i j : MixedIndex M host N =>
      AEDisjoint volume (mixedCell M host N i).cell (mixedCell M host N j).cell) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact M.aeDisjoint (by
        intro h
        exact hij (congrArg Sum.inl (Subtype.ext h)))
    | inr t =>
      change volume ((M.T i.val).cell ∩ simplicialTopCellHull N.complex t)=0
      apply measure_mono_null _ (M.aeDisjoint i.property)
      exact fun _ hx => ⟨hx.1,fillingCell_subset_host M host N haffine t hx.2⟩
  | inr s =>
    cases j with
    | inl j =>
      change volume (simplicialTopCellHull N.complex s ∩ (M.T j.val).cell)=0
      apply measure_mono_null _ (M.aeDisjoint j.property.symm)
      exact fun _ hx => ⟨fillingCell_subset_host M host N haffine s hx.1,hx.2⟩
    | inr t =>
      exact boundaryFittedTopCells_aeDisjoint N
        (fun h => hij (congrArg Sum.inr h))

/-- A genuine mixed mapped mesh, on the exact old open domain. The old
exterior records are retained literally, not reconstructed up to cells. -/
def mixedMesh (haffine : M.WholeMapAffine host) : MappedMesh D where
  n := Fintype.card (MixedIndex M host N)
  nPos := Fintype.card_pos_iff.mpr (mixedIndex_nonempty M host N)
  bounded := M.bounded
  T i := mixedCell M host N ((mixedEnumeration M host N).symm i)
  vertices i := mixedVertices M host N ((mixedEnumeration M host N).symm i)
  independent := by
    intro i
    cases he : (mixedEnumeration M host N).symm i with
    | inl j => simpa only [he,mixedVertices] using M.independent j.val
    | inr s => simpa only [he,mixedVertices] using (physicalTopCellBasis N.complex s).ind
  refSimplex := by
    intro i
    cases he : (mixedEnumeration M host N).symm i with
    | inl j => simpa only [he,mixedCell,mixedVertices] using M.refSimplex j.val
    | inr s => simp only [he,mixedCell,mixedVertices,identitySimplexCell,
        range_physicalTopCellBasis,simplicialTopCellHull]
  interiorsFit := by
    intro i
    cases he : (mixedEnumeration M host N).symm i with
    | inl j => simpa only [he,mixedCell] using M.interiorsFit j.val
    | inr s =>
      simpa only [he,mixedCell,identitySimplexCell] using
        (N.interior_fit s).trans (hostOpen_inside M host)
  interiorsNonempty := by
    intro i
    cases he : (mixedEnumeration M host N).symm i with
    | inl j => simpa only [he,mixedCell] using M.interiorsNonempty j.val
    | inr s =>
      simpa only [he,mixedCell,identitySimplexCell,affineBasisHull,
        range_physicalTopCellBasis,simplicialTopCellHull] using
        affineBasisHull_interior_nonempty (physicalTopCellBasis N.complex s)
  cover := by
    rw [mixedCell_cover M host N haffine]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨mixedEnumeration M host N i,by simpa using hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨(mixedEnumeration M host N).symm i,hi⟩
  aeDisjoint := by
    intro i j hij
    exact mixedCell_aeDisjoint M host N haffine
      (fun h => hij ((mixedEnumeration M host N).symm.injective h))

def mixedExteriorIndex (haffine : M.WholeMapAffine host) (i : Fin M.n) (hi : i≠host) :
    Fin (mixedMesh M host N haffine).n := mixedEnumeration M host N (Sum.inl ⟨i,hi⟩)

def mixedInsertedIndex (haffine : M.WholeMapAffine host) (s : simplicialTopCells N.complex) :
    Fin (mixedMesh M host N haffine).n := mixedEnumeration M host N (Sum.inr s)

@[simp] theorem mixedExterior_cell (haffine : M.WholeMapAffine host)
    (i : Fin M.n) (hi : i≠host) :
    (mixedMesh M host N haffine).T (mixedExteriorIndex M host N haffine i hi)=M.T i := by
  simp only [mixedMesh,mixedExteriorIndex,Equiv.symm_apply_apply,mixedCell]

@[simp] theorem mixedInserted_cell (haffine : M.WholeMapAffine host)
    (s : simplicialTopCells N.complex) :
    (mixedMesh M host N haffine).T (mixedInsertedIndex M host N haffine s)=
      identitySimplexCell N.complex s := by
  simp only [mixedMesh,mixedInsertedIndex,Equiv.symm_apply_apply,mixedCell]

/-- The indices enumerate exactly retained exterior cells and actual
inserted filling cells. This is a property of the produced mesh. -/
theorem mixedIndex_cases (haffine : M.WholeMapAffine host)
    (j : Fin (mixedMesh M host N haffine).n) :
    (∃ i, ∃ (hi : i≠host), j=mixedExteriorIndex M host N haffine i hi) ∨
      ∃ s, j=mixedInsertedIndex M host N haffine s := by
  cases he : (mixedEnumeration M host N).symm j with
  | inl i =>
    exact Or.inl ⟨i.val,i.property,by
      simpa only [mixedExteriorIndex,Equiv.apply_symm_apply] using!
        congrArg (mixedEnumeration M host N) he⟩
  | inr s =>
    exact Or.inr ⟨s,by
      simpa only [mixedInsertedIndex,Equiv.apply_symm_apply] using!
        congrArg (mixedEnumeration M host N) he⟩

theorem mixedInserted_affine (haffine : M.WholeMapAffine host)
    (s : simplicialTopCells N.complex) :
    (mixedMesh M host N haffine).WholeMapAffine (mixedInsertedIndex M host N haffine s) := by
  refine ⟨AffineMap.id ℝ (E d),?_⟩
  rw [mixedInserted_cell]
  intro x hx
  rfl

def mixedParent (haffine : M.WholeMapAffine host)
    (j : Fin (mixedMesh M host N haffine).n) : Fin M.n :=
  match (mixedEnumeration M host N).symm j with
  | .inl i => i.val
  | .inr _ => host

def mixedReference (haffine : M.WholeMapAffine host)
    (j : Fin (mixedMesh M host N haffine).n) : E d →ᵃ[ℝ] E d :=
  match (mixedEnumeration M host N).symm j with
  | .inl _ => AffineMap.id ℝ (E d)
  | .inr _ => (chartEquiv M host haffine).symm.toAffineMap

@[simp] theorem mixedExterior_parent (haffine : M.WholeMapAffine host)
    (i : Fin M.n) (hi : i≠host) :
    mixedParent M host N haffine (mixedExteriorIndex M host N haffine i hi)=i := by
  simp only [mixedParent,mixedExteriorIndex,Equiv.symm_apply_apply]

@[simp] theorem mixedInserted_parent (haffine : M.WholeMapAffine host)
    (s : simplicialTopCells N.complex) :
    mixedParent M host N haffine (mixedInsertedIndex M host N haffine s)=host := by
  simp only [mixedParent,mixedInsertedIndex,Equiv.symm_apply_apply]

theorem mixedReference_into (haffine : M.WholeMapAffine host)
    (j : Fin (mixedMesh M host N haffine).n) :
    MapsTo (mixedReference M host N haffine j) ((mixedMesh M host N haffine).T j).refCell
      (M.T (mixedParent M host N haffine j)).refCell := by
  rcases mixedIndex_cases M host N haffine j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · rw [mixedExterior_cell,mixedExterior_parent]
    simp only [mixedReference,
      mixedExteriorIndex,Equiv.symm_apply_apply]
    exact fun _ hx => hx
  · rw [mixedInserted_cell,mixedInserted_parent]
    simp only [mixedReference,
      mixedInsertedIndex,Equiv.symm_apply_apply]
    intro x hx
    have hxhost := fillingCell_subset_host M host N haffine s hx
    change (chartEquiv M host haffine).symm x ∈ (M.T host).refCell
    rw [← chartEquiv_inverse M host haffine hxhost]
    exact (M.T host).mapsInverse hxhost

theorem mixedUnchanged (haffine : M.WholeMapAffine host)
    (j : Fin (mixedMesh M host N haffine).n) :
    EqOn ((mixedMesh M host N haffine).T j).forward
      ((M.T (mixedParent M host N haffine j)).forward ∘ mixedReference M host N haffine j)
      ((mixedMesh M host N haffine).T j).refCell := by
  rcases mixedIndex_cases M host N haffine j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · rw [mixedExterior_cell,mixedExterior_parent]
    simp only [mixedReference,
      mixedExteriorIndex,Equiv.symm_apply_apply]
    intro x hx
    rfl
  · rw [mixedInserted_cell,mixedInserted_parent]
    simp only [mixedReference,
      mixedInsertedIndex,Equiv.symm_apply_apply]
    intro x hx
    have hxhost := fillingCell_subset_host M host N haffine s hx
    change x=(M.T host).forward ((chartEquiv M host haffine).symm x)
    rw [← chartEquiv_inverse M host haffine hxhost]
    exact ((M.T host).rightInverse hxhost).symm

theorem mixedEveryExterior (haffine : M.WholeMapAffine host)
    (i : Fin M.n) (hi : i≠host) :
    ∃ j, (mixedMesh M host N haffine).T j=M.T i :=
  ⟨mixedExteriorIndex M host N haffine i hi,mixedExterior_cell M host N haffine i hi⟩

theorem mixedNoExtraExterior (haffine : M.WholeMapAffine host)
    (j : Fin (mixedMesh M host N haffine).n) (hj : mixedParent M host N haffine j≠host) :
    (mixedMesh M host N haffine).T j=M.T (mixedParent M host N haffine j) := by
  rcases mixedIndex_cases M host N haffine j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · simp only [mixedExterior_cell,mixedExterior_parent]
  · exact (hj (mixedInserted_parent M host N haffine s)).elim

/-- Entire original full mapped Pk spaces are retained by this actual
geometric subdivision. No face matching or Ritz conjugacy is presumed. -/
def mixedSubdivision (haffine : M.WholeMapAffine host) (k : ℕ) :
    MappedSubdivision (fun _ => k) M.T (fun _ => k) (mixedMesh M host N haffine).T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ (mixedParent M host N haffine)
    (mixedReference M host N haffine) (mixedReference_into M host N haffine)
    (mixedUnchanged M host N haffine) (fun _ => le_rfl)

theorem mixedFullSpace_le (haffine : M.WholeMapAffine host) (k : ℕ) :
    (M.pkStage k).V ≤ ((mixedMesh M host N haffine).pkStage k).V :=
  (mixedSubdivision M host N haffine k).fullSpace_le D

end Mixed
end RitzPk.Completion.Public.AvailableHost
