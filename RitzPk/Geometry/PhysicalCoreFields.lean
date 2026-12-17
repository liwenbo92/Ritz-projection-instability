import RitzPk.Geometry.FinitePhysicalCore
import RitzPk.Interface.CollarFields
import RitzMain.Realization.UniformHostCollarCover

/-! # Complete matched fields on the actual finite core and collar

The finite joins already construct actual meshes.  Here restriction and
assembly identify their **full** cell-polynomial tuple spaces with the
matching component fields.  In particular the completed mesh is a raw
core/collar fiber product, not a product of boundary trace quotients.

These equivalences say nothing by themselves about H01 on an arbitrary
open domain.  Outer zero trace is recorded as a distinct algebraic
kernel; the actual-domain Sobolev realization remains a separate step.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set MeasureTheory
open scoped Classical BigOperators

variable {d : ℕ}

abbrev meshMatchedPk {D : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh D) (k : ℕ) :=
  matchedLocalPk (fun _ : simplicialTopCells M.complex => k)
    (simplicialTopCellHull M.complex)

/-- Actual cell-integrated mixed energy, with the finite cell indexing
provided by the actual mesh. -/
def meshFieldEnergy {D : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh D) (k : ℕ) (p q : meshMatchedPk M k) : ℝ :=
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  matchedEnergy p q

/-- A top cell is genuinely full-dimensional.  This justifies polynomial
uniqueness when the component indexing of a join repeats a cell. -/
theorem topCellInterior_nonempty (K : PkComplex d) (s : simplicialTopCells K) :
    (interior (simplicialTopCellHull K s)).Nonempty := by
  change (interior (convexHull ℝ (s.val : Set (E d)))).Nonempty
  rw [← range_physicalTopCellBasis K s]
  exact affineBasisHull_interior_nonempty _

/-- Energy may be reindexed only by a bijection.  The field equivalence
itself permits repeated cells, but a mere surjection does not justify
this sum identity. -/
theorem cellCoverMatchedPkEquiv_energy {ι τ : Type*} [Fintype ι] [Fintype τ]
    (k : ℕ) (sourceCells : ι → Set (E d)) (targetCells : τ → Set (E d))
    (j : ι → τ) (hj : Function.Bijective j)
    (hcell : ∀ i, sourceCells i = targetCells (j i))
    (hne : ∀ t, (interior (targetCells t)).Nonempty)
    (p q : matchedLocalPk (fun _ : ι => k) sourceCells) :
    matchedEnergy
      ((cellCoverMatchedPkEquiv k sourceCells targetCells j hj.2 hcell hne).symm p)
      ((cellCoverMatchedPkEquiv k sourceCells targetCells j hj.2 hcell hne).symm q) =
      matchedEnergy p q := by
  unfold matchedEnergy
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective j hj)
  intro i
  change (∫ x in sourceCells i,
    inner ℝ (gradient (p.val i).val x) (gradient (q.val i).val x)) =
    ∫ x in targetCells (j i),
      inner ℝ
        (gradient ((coverDescendMatchedPk k sourceCells targetCells j hj.2 hcell p).val (j i)).val x)
        (gradient ((coverDescendMatchedPk k sourceCells targetCells j hj.2 hcell q).val (j i)).val x)
  rw [← hcell i,
    coverDescendMatchedPk_at_index k sourceCells targetCells j hj.2 hcell hne p i,
    coverDescendMatchedPk_at_index k sourceCells targetCells j hj.2 hcell hne q i]

section FiniteJoin
variable {I : Type*} (K : I → PkComplex d)
variable (cross : ∀ i j, i ≠ j → ∀ s ∈ (K i).faces, ∀ t ∈ (K j).faces,
  convexHull ℝ (s : Set (E d)) ∩ convexHull ℝ (t : Set (E d)) ⊆
    convexHull ℝ ((s : Set (E d)) ∩ (t : Set (E d))))

/-- The literal component top face as a top face of the actual join. -/
def joinTopIndex : (Σ i, simplicialTopCells (K i)) →
    simplicialTopCells (joinFiniteComplex K cross) :=
  fun a => ⟨a.2.val, mem_iUnion.mpr ⟨a.1,a.2.property.1⟩,a.2.property.2⟩

theorem joinTopIndex_surjective : Function.Surjective (joinTopIndex K cross) := by
  intro s
  obtain ⟨i,hi⟩ := mem_iUnion.mp s.property.1
  refine ⟨⟨i,⟨s.val,hi,s.property.2⟩⟩,?_⟩
  apply Subtype.ext
  rfl

/-- Complete component fields with actual cross matching are equivalent
to all full matched fields on the literal joined complex. -/
def joinMatchedPkEquiv (k : ℕ) :
    componentMatchedPk
      (fun i (_ : simplicialTopCells (K i)) => k)
      (fun i => simplicialTopCellHull (K i)) ≃ₗ[ℝ]
    matchedLocalPk (fun _ : simplicialTopCells (joinFiniteComplex K cross) => k)
      (simplicialTopCellHull (joinFiniteComplex K cross)) :=
  (componentMatchedPkEquiv
    (fun i (_ : simplicialTopCells (K i)) => k)
    (fun i => simplicialTopCellHull (K i))).trans
      (cellCoverMatchedPkEquiv k
        (fun a : Σ i, simplicialTopCells (K i) => simplicialTopCellHull (K a.1) a.2)
        (simplicialTopCellHull (joinFiniteComplex K cross))
        (joinTopIndex K cross) (joinTopIndex_surjective K cross)
        (fun _ => rfl)
        (topCellInterior_nonempty (joinFiniteComplex K cross))).symm

theorem joinMatchedPkEquiv_component (k : ℕ)
    (p : componentMatchedPk
      (fun i (_ : simplicialTopCells (K i)) => k)
      (fun i => simplicialTopCellHull (K i)))
    (i : I) (s : simplicialTopCells (K i)) :
    (joinMatchedPkEquiv K cross k p).val (joinTopIndex K cross ⟨i,s⟩) =
      (p.val i).val s := by
  exact coverDescendMatchedPk_at_index k
    (fun a : Σ i, simplicialTopCells (K i) => simplicialTopCellHull (K a.1) a.2)
    (simplicialTopCellHull (joinFiniteComplex K cross))
    (joinTopIndex K cross) (joinTopIndex_surjective K cross)
    (fun _ => rfl)
    (topCellInterior_nonempty (joinFiniteComplex K cross))
    (assembleComponentMatchedPk
      (fun i (_ : simplicialTopCells (K i)) => k)
      (fun i => simplicialTopCellHull (K i)) p) ⟨i,s⟩

theorem joinMatchedPkEquiv_energy [Fintype I]
    [∀ i, Fintype (simplicialTopCells (K i))]
    [Fintype (simplicialTopCells (joinFiniteComplex K cross))]
    (hinj : Function.Injective (joinTopIndex K cross)) (k : ℕ)
    (p q : componentMatchedPk
      (fun i (_ : simplicialTopCells (K i)) => k)
      (fun i => simplicialTopCellHull (K i))) :
    matchedEnergy (joinMatchedPkEquiv K cross k p) (joinMatchedPkEquiv K cross k q) =
      ∑ i, matchedEnergy (p.val i) (q.val i) := by
  calc
    _ = matchedEnergy
        (assembleComponentMatchedPk (fun i (_ : simplicialTopCells (K i)) => k)
          (fun i => simplicialTopCellHull (K i)) p)
        (assembleComponentMatchedPk (fun i (_ : simplicialTopCells (K i)) => k)
          (fun i => simplicialTopCellHull (K i)) q) :=
      cellCoverMatchedPkEquiv_energy k
        (fun a : Σ i, simplicialTopCells (K i) => simplicialTopCellHull (K a.1) a.2)
        (simplicialTopCellHull (joinFiniteComplex K cross))
        (joinTopIndex K cross) ⟨hinj,joinTopIndex_surjective K cross⟩
        (fun _ => rfl) (topCellInterior_nonempty (joinFiniteComplex K cross)) _ _
    _ = _ := by
      simp only [matchedEnergy,Fintype.sum_sigma] <;> rfl

end FiniteJoin

/-- An actual incident full cell at each point of the actual boundary. -/
theorem exists_boundaryTopCell {D : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh D) (x : frontier (D : Set (E d))) :
    ∃ s : simplicialTopCells M.complex, x.val ∈ simplicialTopCellHull M.complex s := by
  obtain ⟨s,hs,hx,_⟩ := M.boundary_fit x.val x.property
  obtain ⟨t,hst⟩ := face_in_topCell M hs
  exact ⟨t,convexHull_mono (by exact_mod_cast hst) hx⟩

def boundaryTopCell {D : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh D) (x : frontier (D : Set (E d))) :
    simplicialTopCells M.complex := (exists_boundaryTopCell M x).choose

theorem boundaryTopCell_incident {D : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh D) (x : frontier (D : Set (E d))) :
    x.val ∈ simplicialTopCellHull M.complex (boundaryTopCell M x) :=
  (exists_boundaryTopCell M x).choose_spec

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

abbrev coreStepFieldComponents (M : G.CoreMesh) (k : ℕ) :=
  componentMatchedPk
    (fun i (_ : simplicialTopCells (G.coreComponentMesh M i).complex) => k)
    (fun i => simplicialTopCellHull (G.coreComponentMesh M i).complex)

/-- Each successor core contains all frame and all genuine child-core
fields.  No child is replaced by its terminal boundary trace. -/
def coreStepFieldAssembly (M : G.CoreMesh) (k : ℕ) :
    G.coreStepFieldComponents M k ≃ₗ[ℝ] meshMatchedPk (G.coreStepMesh M) k :=
  joinMatchedPkEquiv (fun i => (G.coreComponentMesh M i).complex)
    (G.coreComponent_cross M) k

def finiteCoreFieldAssembly (n k : ℕ) :
    G.coreStepFieldComponents (G.finiteCore n) k ≃ₗ[ℝ]
      meshMatchedPk (G.finiteCore (n+1)).val k :=
  G.coreStepFieldAssembly (G.finiteCore n) k

/-- The source's whole-face collar matching supplies an incident full
collar cell at every point of the parent boundary. -/
theorem exists_innerCollarTopCell (x : G.Boundary) :
    ∃ s : simplicialTopCells G.collarMesh.complex,
      x.val ∈ simplicialTopCellHull G.collarMesh.complex s := by
  obtain ⟨s,hs,hx,hB⟩ := G.capMesh.boundary_fit x.val x.property
  have hc : convexHull ℝ (s : Set (E d)) ∈ traceFaceSets G.collarMesh G.Boundary := by
    rw [G.collarMatch]
    exact ⟨s,hs,rfl,hB⟩
  obtain ⟨t,ht,he,_⟩ := hc
  obtain ⟨T,htT⟩ := face_in_topCell G.collarMesh ht
  exact ⟨T,convexHull_mono (by exact_mod_cast htT) (he ▸ hx)⟩

def innerCollarTopCell (x : G.Boundary) : simplicialTopCells G.collarMesh.complex :=
  (G.exists_innerCollarTopCell x).choose

theorem innerCollarTopCell_incident (x : G.Boundary) :
    x.val ∈ simplicialTopCellHull G.collarMesh.complex (G.innerCollarTopCell x) :=
  (G.exists_innerCollarTopCell x).choose_spec

/-- Cross-component intersections lie on the actual parent frontier.
This is the geometric premise for raw trace assembly, proved from the
actual open core/collar domains rather than from equality of closures. -/
theorem core_collar_meet_boundary (M : G.CoreMesh)
    (s : simplicialTopCells M.val.complex) (t : simplicialTopCells G.collarMesh.complex)
    (x : E d) (hs : x ∈ simplicialTopCellHull M.val.complex s)
    (ht : x ∈ simplicialTopCellHull G.collarMesh.complex t) : x ∈ G.Boundary := by
  have hp : x ∈ closure (G.parent : Set (E d)) := by
    rw [← M.val.carrier_eq]
    exact _root_.Geometry.SimplicialComplex.convexHull_subset_space s.property.1 hs
  have hc : x ∈ closure (G.collar : Set (E d)) := by
    rw [← G.collarMesh.carrier_eq]
    exact _root_.Geometry.SimplicialComplex.convexHull_subset_space t.property.1 ht
  have hout : closure (G.collar : Set (E d)) ⊆ (G.parent : Set (E d))ᶜ := by
    apply closure_minimal _ G.parent.isOpen.isClosed_compl
    intro y hy hyp
    rw [G.collarEq] at hy
    exact hy.2 (subset_closure hyp)
  change x ∈ closure (G.parent : Set (E d)) \ interior (G.parent : Set (E d))
  exact ⟨hp,fun hi => hout hc (interior_subset hi)⟩

abbrev coreCollarFieldPair (M : G.CoreMesh) (k : ℕ) :=
  collarFieldPair
    (fun _ : simplicialTopCells M.val.complex => k)
    (fun _ : simplicialTopCells G.collarMesh.complex => k)
    (simplicialTopCellHull M.val.complex)
    (simplicialTopCellHull G.collarMesh.complex)
    G.Boundary (boundaryTopCell M.val) G.innerCollarTopCell

/-- The pair is raw: the core root constant and the collar's trace must
agree literally, while the collar's other variables are unrestricted. -/
def coreCollarSumAssembly (M : G.CoreMesh) (k : ℕ) :
    G.coreCollarFieldPair M k ≃ₗ[ℝ]
      matchedLocalPk
        (fun _ : Sum (simplicialTopCells M.val.complex)
          (simplicialTopCells G.collarMesh.complex) => k)
        (Sum.elim (simplicialTopCellHull M.val.complex)
          (simplicialTopCellHull G.collarMesh.complex)) :=
  constantCollarFieldPairEquiv k _ _ G.Boundary (boundaryTopCell M.val)
    G.innerCollarTopCell (boundaryTopCell_incident M.val)
    G.innerCollarTopCell_incident (G.core_collar_meet_boundary M)

/-- The component cell map into the already constructed completed mesh. -/
def completedSumIndex (n : ℕ) :
    Sum (simplicialTopCells (G.finiteCore n).val.complex)
      (simplicialTopCells G.collarMesh.complex) →
      simplicialTopCells (G.completedMesh n).complex
  | Sum.inl s => ⟨s.val,mem_iUnion.mpr ⟨false,s.property.1⟩,s.property.2⟩
  | Sum.inr t => ⟨t.val,mem_iUnion.mpr ⟨true,t.property.1⟩,t.property.2⟩

theorem completedSumIndex_surjective (n : ℕ) :
    Function.Surjective (G.completedSumIndex n) := by
  intro s
  obtain ⟨i,hi⟩ := mem_iUnion.mp s.property.1
  cases i
  · refine ⟨Sum.inl ⟨s.val,hi,s.property.2⟩,?_⟩
    apply Subtype.ext
    rfl
  · refine ⟨Sum.inr ⟨s.val,hi,s.property.2⟩,?_⟩
    apply Subtype.ext
    rfl

theorem completedSumIndex_injective (n : ℕ) :
    Function.Injective (G.completedSumIndex n) := by
  intro a b h
  have hv := congrArg Subtype.val h
  cases a with
  | inl s =>
    cases b with
    | inl t => exact congrArg Sum.inl (Subtype.ext hv)
    | inr t =>
      obtain ⟨x,hx⟩ := topCellInterior_nonempty (G.finiteCore n).val.complex s
      have hy : x ∈ interior (simplicialTopCellHull G.collarMesh.complex t) := by
        change x ∈ interior (convexHull ℝ (t.val : Set (E d)))
        change s.val = t.val at hv
        rw [← hv]
        exact hx
      have hp := (G.finiteCore n).val.interior_fit s hx
      have hc := G.collarMesh.interior_fit t hy
      rw [G.collarEq] at hc
      exact (hc.2 (subset_closure hp)).elim
  | inr s =>
    cases b with
    | inl t =>
      obtain ⟨x,hx⟩ := topCellInterior_nonempty (G.finiteCore n).val.complex t
      have hy : x ∈ interior (simplicialTopCellHull G.collarMesh.complex s) := by
        change x ∈ interior (convexHull ℝ (s.val : Set (E d)))
        change s.val = t.val at hv
        rw [hv]
        exact hx
      have hp := (G.finiteCore n).val.interior_fit t hx
      have hc := G.collarMesh.interior_fit s hy
      rw [G.collarEq] at hc
      exact (hc.2 (subset_closure hp)).elim
    | inr t => exact congrArg Sum.inr (Subtype.ext hv)

theorem completedSumIndex_cell (n : ℕ)
    (s : Sum (simplicialTopCells (G.finiteCore n).val.complex)
      (simplicialTopCells G.collarMesh.complex)) :
    Sum.elim (simplicialTopCellHull (G.finiteCore n).val.complex)
      (simplicialTopCellHull G.collarMesh.complex) s =
      simplicialTopCellHull (G.completedMesh n).complex (G.completedSumIndex n s) := by
  cases s <;> rfl

/-- Full raw core/collar fields and full fields on the actual completed
mesh are mutually inverse.  Every cap kernel and every collar mode is
present, whether or not it is used by a later minimizer. -/
def completedFieldAssembly (n k : ℕ) :
    G.coreCollarFieldPair (G.finiteCore n) k ≃ₗ[ℝ]
      meshMatchedPk (G.completedMesh n) k :=
  (G.coreCollarSumAssembly (G.finiteCore n) k).trans
    (cellCoverMatchedPkEquiv k
      (Sum.elim (simplicialTopCellHull (G.finiteCore n).val.complex)
        (simplicialTopCellHull G.collarMesh.complex))
      (simplicialTopCellHull (G.completedMesh n).complex)
      (G.completedSumIndex n) (G.completedSumIndex_surjective n)
      (G.completedSumIndex_cell n)
      (topCellInterior_nonempty (G.completedMesh n).complex)).symm

theorem completedFieldAssembly_core (n k : ℕ)
    (p : G.coreCollarFieldPair (G.finiteCore n) k)
    (s : simplicialTopCells (G.finiteCore n).val.complex) :
    (G.completedFieldAssembly n k p).val (G.completedSumIndex n (Sum.inl s)) =
      p.val.1.val s := by
  exact coverDescendMatchedPk_at_index k
    (Sum.elim (simplicialTopCellHull (G.finiteCore n).val.complex)
      (simplicialTopCellHull G.collarMesh.complex))
    (simplicialTopCellHull (G.completedMesh n).complex)
    (G.completedSumIndex n) (G.completedSumIndex_surjective n)
    (G.completedSumIndex_cell n)
    (topCellInterior_nonempty (G.completedMesh n).complex)
    (G.coreCollarSumAssembly (G.finiteCore n) k p) (Sum.inl s)

theorem completedFieldAssembly_collar (n k : ℕ)
    (p : G.coreCollarFieldPair (G.finiteCore n) k)
    (s : simplicialTopCells G.collarMesh.complex) :
    (G.completedFieldAssembly n k p).val (G.completedSumIndex n (Sum.inr s)) =
      p.val.2.val s := by
  exact coverDescendMatchedPk_at_index k
    (Sum.elim (simplicialTopCellHull (G.finiteCore n).val.complex)
      (simplicialTopCellHull G.collarMesh.complex))
    (simplicialTopCellHull (G.completedMesh n).complex)
    (G.completedSumIndex n) (G.completedSumIndex_surjective n)
    (G.completedSumIndex_cell n)
    (topCellInterior_nonempty (G.completedMesh n).complex)
    (G.coreCollarSumAssembly (G.finiteCore n) k p) (Sum.inr s)

/-- Exact mixed core/collar energy on the actual completed mesh. The
no-duplicate top-cell proof, not surjectivity alone, justifies this sum. -/
theorem completedFieldAssembly_energy (n k : ℕ)
    (p q : G.coreCollarFieldPair (G.finiteCore n) k) :
    meshFieldEnergy (G.completedMesh n) k
      (G.completedFieldAssembly n k p) (G.completedFieldAssembly n k q) =
      meshFieldEnergy (G.finiteCore n).val k p.val.1 q.val.1 +
        meshFieldEnergy G.collarMesh k p.val.2 q.val.2 := by
  letI : Fintype (simplicialTopCells (G.finiteCore n).val.complex) :=
    (simplicialTopCells_finite _ (G.finiteCore n).val.finite_faces).fintype
  letI : Fintype (simplicialTopCells G.collarMesh.complex) :=
    (simplicialTopCells_finite _ G.collarMesh.finite_faces).fintype
  letI : Fintype (simplicialTopCells (G.completedMesh n).complex) :=
    (simplicialTopCells_finite _ (G.completedMesh n).finite_faces).fintype
  calc
    _ = matchedEnergy (G.coreCollarSumAssembly (G.finiteCore n) k p)
        (G.coreCollarSumAssembly (G.finiteCore n) k q) :=
      cellCoverMatchedPkEquiv_energy k
        (Sum.elim (simplicialTopCellHull (G.finiteCore n).val.complex)
          (simplicialTopCellHull G.collarMesh.complex))
        (simplicialTopCellHull (G.completedMesh n).complex)
        (G.completedSumIndex n)
        ⟨G.completedSumIndex_injective n,G.completedSumIndex_surjective n⟩
        (G.completedSumIndex_cell n) (topCellInterior_nonempty (G.completedMesh n).complex) _ _
    _ = _ := by
      unfold matchedEnergy
      rw [Fintype.sum_sum_type] <;> rfl

theorem completedFieldAssembly_restrict_core (n k : ℕ)
    (p : meshMatchedPk (G.completedMesh n) k)
    (s : simplicialTopCells (G.finiteCore n).val.complex) :
    ((G.completedFieldAssembly n k).symm p).val.1.val s =
      p.val (G.completedSumIndex n (Sum.inl s)) := by
  have h := G.completedFieldAssembly_core n k ((G.completedFieldAssembly n k).symm p) s
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

theorem completedFieldAssembly_restrict_collar (n k : ℕ)
    (p : meshMatchedPk (G.completedMesh n) k)
    (s : simplicialTopCells G.collarMesh.complex) :
    ((G.completedFieldAssembly n k).symm p).val.2.val s =
      p.val (G.completedSumIndex n (Sum.inr s)) := by
  have h := G.completedFieldAssembly_collar n k ((G.completedFieldAssembly n k).symm p) s
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

/-- Actual outer-boundary incidence, obtained from the proved whole
collar-face cover rather than a guessed boundary node set. -/
theorem exists_outerCollarTopCell (x : frontier (G.outer : Set (E d))) :
    ∃ s : simplicialTopCells G.collarMesh.complex,
      x.val ∈ simplicialTopCellHull G.collarMesh.complex s := by
  obtain ⟨s,hs,hx,_⟩ := G.outerBoundaryCover_proved x.val x.property
  obtain ⟨t,hst⟩ := face_in_topCell G.collarMesh hs
  exact ⟨t,convexHull_mono (by exact_mod_cast hst) hx⟩

def outerCollarTopCell (x : frontier (G.outer : Set (E d))) :
    simplicialTopCells G.collarMesh.complex :=
  (G.exists_outerCollarTopCell x).choose

theorem outerCollarTopCell_incident (x : frontier (G.outer : Set (E d))) :
    x.val ∈ simplicialTopCellHull G.collarMesh.complex (G.outerCollarTopCell x) :=
  (G.exists_outerCollarTopCell x).choose_spec

def collarOuterTrace (k : ℕ) :
    meshMatchedPk G.collarMesh k →ₗ[ℝ] (frontier (G.outer : Set (E d)) → ℝ) :=
  fullTrace (fun _ : simplicialTopCells G.collarMesh.complex => k)
    (simplicialTopCellHull G.collarMesh.complex)
    (frontier (G.outer : Set (E d))) G.outerCollarTopCell

def completedOuterTrace (n k : ℕ) :
    meshMatchedPk (G.completedMesh n) k →ₗ[ℝ]
      (frontier (G.outer : Set (E d)) → ℝ) :=
  fullTrace (fun _ : simplicialTopCells (G.completedMesh n).complex => k)
    (simplicialTopCellHull (G.completedMesh n).complex)
    (frontier (G.outer : Set (E d)))
    (fun x => G.completedSumIndex n (Sum.inr (G.outerCollarTopCell x)))

theorem completedFieldAssembly_outerTrace (n k : ℕ)
    (p : G.coreCollarFieldPair (G.finiteCore n) k) :
    G.completedOuterTrace n k (G.completedFieldAssembly n k p) =
      G.collarOuterTrace k p.val.2 := by
  funext x
  exact congrArg (fun q : totalDegreeSpace d k => q.val x.val)
    (G.completedFieldAssembly_collar n k p (G.outerCollarTopCell x))

/-- This is only the pointwise outer-zero-trace kernel in full fields.
Its name deliberately makes no claim of an H01 equivalence. -/
def coreCollarOuterZero (n k : ℕ) :
    Submodule ℝ (G.coreCollarFieldPair (G.finiteCore n) k) :=
  LinearMap.ker ((G.collarOuterTrace k).comp
    (rawTraceFiberRight _ _))

def completedOuterZero (n k : ℕ) :
    Submodule ℝ (meshMatchedPk (G.completedMesh n) k) :=
  LinearMap.ker (G.completedOuterTrace n k)

/-- The outer-zero condition is transported by the proved full-field
assembly, without replacing it by a zero inner quotient trace. -/
def completedOuterZeroEquiv (n k : ℕ) :
    G.coreCollarOuterZero n k ≃ₗ[ℝ] G.completedOuterZero n k where
  toFun p := ⟨G.completedFieldAssembly n k p.val, by
    change G.completedOuterTrace n k (G.completedFieldAssembly n k p.val) = 0
    rw [G.completedFieldAssembly_outerTrace]
    exact p.property⟩
  invFun p := ⟨(G.completedFieldAssembly n k).symm p.val, by
    change G.collarOuterTrace k ((G.completedFieldAssembly n k).symm p.val).val.2 = 0
    rw [← G.completedFieldAssembly_outerTrace,
      LinearEquiv.apply_symm_apply]
    exact p.property⟩
  left_inv p := by
    apply Subtype.ext
    exact (G.completedFieldAssembly n k).symm_apply_apply p.val
  right_inv p := by
    apply Subtype.ext
    exact (G.completedFieldAssembly n k).apply_symm_apply p.val
  map_add' p q := by
    apply Subtype.ext
    exact (G.completedFieldAssembly n k).map_add p.val q.val
  map_smul' r p := by
    apply Subtype.ext
    exact (G.completedFieldAssembly n k).map_smul r p.val

end PhysicalFrameGeometry
end RitzPk
