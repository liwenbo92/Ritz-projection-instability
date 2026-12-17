import RitzPk.Interface.PolynomialMeshWeld

/-! # Full matched fields and component assembly

These are algebraic restriction/assembly theorems for the **whole**
matched polynomial tuple space.  All cell polynomials, including bubbles
and their constants, remain in the domain of the maps.  There is no
harmonicity, cap-minimization, trace quotient or outer boundary condition.

The second construction permits repeated cell indices.  Descent is an
actual proved inverse when every target cell has nonempty interior:
agreement on that cell determines the entire polynomial function.  This
is useful for the literal top-cell indexing of a finite mesh join.

No identification with H01 is asserted here.  That requires the actual
domain and the separate forward/reverse Sobolev realization theorems.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ}

section Components
variable {I : Type*} {J : I → Type*}
variable (degree : ∀ i, J i → ℕ) (cells : ∀ i, J i → Set (E d))

/-- A full matched field on each component, with equality of the actual
raw values on every cross-component cell intersection. -/
def componentMatchedPk : Submodule ℝ (∀ i, matchedLocalPk (degree i) (cells i)) where
  carrier := {p | ∀ i j a b x, x ∈ cells i a → x ∈ cells j b →
    ((p i).val a).val x = ((p j).val b).val x}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    intro i j a b x ha hb
    change ((p i).val a).val x + ((q i).val a).val x = ((p j).val b).val x + ((q j).val b).val x
    rw [hp i j a b x ha hb, hq i j a b x ha hb]
  smul_mem' r p hp := by
    intro i j a b x ha hb
    change r * _ = r * _
    rw [hp i j a b x ha hb]

/-- Flatten all component polynomials.  No degree of freedom is removed. -/
def assembleComponentMatchedPk :
    componentMatchedPk degree cells →ₗ[ℝ]
      matchedLocalPk (fun a : Sigma J => degree a.1 a.2)
        (fun a : Sigma J => cells a.1 a.2) where
  toFun p := ⟨fun a => (p.val a.1).val a.2, by
    intro a b x ha hb
    exact p.property a.1 b.1 a.2 b.2 x ha hb⟩
  map_add' p q := by apply Subtype.ext; rfl
  map_smul' r p := by apply Subtype.ext; rfl

/-- Restrict a full field to every component, retaining the full cross
matching relation rather than only boundary quotient coordinates. -/
def restrictComponentMatchedPk :
    matchedLocalPk (fun a : Sigma J => degree a.1 a.2)
        (fun a : Sigma J => cells a.1 a.2) →ₗ[ℝ]
      componentMatchedPk degree cells where
  toFun p := ⟨fun i => ⟨fun a => p.val ⟨i,a⟩, by
      intro a b x ha hb
      exact p.property ⟨i,a⟩ ⟨i,b⟩ x ha hb⟩, by
    intro i j a b x ha hb
    exact p.property ⟨i,a⟩ ⟨j,b⟩ x ha hb⟩
  map_add' p q := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl
  map_smul' r p := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl

@[simp] theorem assembleComponentMatchedPk_apply
    (p : componentMatchedPk degree cells) (i : I) (a : J i) :
    (assembleComponentMatchedPk degree cells p).val ⟨i,a⟩ = (p.val i).val a := rfl

@[simp] theorem restrict_assembleComponentMatchedPk
    (p : componentMatchedPk degree cells) :
    restrictComponentMatchedPk degree cells (assembleComponentMatchedPk degree cells p) = p := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  rfl

@[simp] theorem assemble_restrictComponentMatchedPk
    (p : matchedLocalPk (fun a : Sigma J => degree a.1 a.2)
      (fun a : Sigma J => cells a.1 a.2)) :
    assembleComponentMatchedPk degree cells (restrictComponentMatchedPk degree cells p) = p := by
  apply Subtype.ext
  funext a
  cases a
  rfl

/-- The actual inverse assembly/restriction equivalence for complete
component fields.  Its inverse laws are proved from the tuple definitions. -/
def componentMatchedPkEquiv :
    componentMatchedPk degree cells ≃ₗ[ℝ]
      matchedLocalPk (fun a : Sigma J => degree a.1 a.2)
        (fun a : Sigma J => cells a.1 a.2) where
  toFun := assembleComponentMatchedPk degree cells
  invFun := restrictComponentMatchedPk degree cells
  left_inv := restrict_assembleComponentMatchedPk degree cells
  right_inv := assemble_restrictComponentMatchedPk degree cells
  map_add' := (assembleComponentMatchedPk degree cells).map_add
  map_smul' := (assembleComponentMatchedPk degree cells).map_smul

end Components

section CellCover
variable {ι τ : Type*} (k : ℕ) (cells : τ → Set (E d))
variable (j : ι → τ) (hj : Function.Surjective j)

/-- The existing whole-cell restriction, specialized to a common degree. -/
def pullbackMatchedPk :
    matchedLocalPk (fun _ : τ => k) cells →ₗ[ℝ]
      matchedLocalPk (fun _ : ι => k) (cells ∘ j) :=
  restrictMatchedLocalPk (fun _ : τ => k) cells j

/-- Choose a component occurrence of every cell.  Cross matching will
prove that this choice does not lose or duplicate polynomial information. -/
def descendMatchedPk :
    matchedLocalPk (fun _ : ι => k) (cells ∘ j) →ₗ[ℝ]
      matchedLocalPk (fun _ : τ => k) cells where
  toFun p := ⟨fun t => p.val (hj t).choose, by
    intro s t x hs ht
    apply p.property (hj s).choose (hj t).choose x
    · simpa only [Function.comp_apply, (hj s).choose_spec] using hs
    · simpa only [Function.comp_apply, (hj t).choose_spec] using ht⟩
  map_add' p q := by apply Subtype.ext; rfl
  map_smul' r p := by apply Subtype.ext; rfl

@[simp] theorem descend_pullbackMatchedPk
    (p : matchedLocalPk (fun _ : τ => k) cells) :
    descendMatchedPk k cells j hj (pullbackMatchedPk k cells j p) = p := by
  apply Subtype.ext
  funext t
  change p.val (j (hj t).choose) = p.val t
  rw [(hj t).choose_spec]

/-- A repeated full-dimensional cell has only one polynomial function.
The interior hypothesis is needed; equality on a face alone would not
recover a polynomial's normal modes. -/
theorem pullback_descendMatchedPk
    (hne : ∀ t, (interior (cells t)).Nonempty)
    (p : matchedLocalPk (fun _ : ι => k) (cells ∘ j)) :
    pullbackMatchedPk k cells j (descendMatchedPk k cells j hj p) = p := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change (p.val (hj (j i)).choose).val = (p.val i).val
  apply totalDegree_eq_of_eqOn_open
    (p.val (hj (j i)).choose).property (p.val i).property
    isOpen_interior (hne (j i))
  intro x hx
  apply p.property (hj (j i)).choose i x
  · simpa only [Function.comp_apply, (hj (j i)).choose_spec] using interior_subset hx
  · exact interior_subset hx

/-- Full fields on a covering cell index and on the actual cell set are
linearly equivalent, even when the covering index has duplicate cells. -/
def reindexMatchedPkEquiv (hne : ∀ t, (interior (cells t)).Nonempty) :
    matchedLocalPk (fun _ : τ => k) cells ≃ₗ[ℝ]
      matchedLocalPk (fun _ : ι => k) (cells ∘ j) where
  toFun := pullbackMatchedPk k cells j
  invFun := descendMatchedPk k cells j hj
  left_inv := descend_pullbackMatchedPk k cells j hj
  right_inv := pullback_descendMatchedPk k cells j hj hne
  map_add' := (pullbackMatchedPk k cells j).map_add
  map_smul' := (pullbackMatchedPk k cells j).map_smul

@[simp] theorem descendMatchedPk_at_index
    (hne : ∀ t, (interior (cells t)).Nonempty)
    (p : matchedLocalPk (fun _ : ι => k) (cells ∘ j)) (i : ι) :
    (descendMatchedPk k cells j hj p).val (j i) = p.val i := by
  have h := congrArg (fun q : matchedLocalPk (fun _ : ι => k) (cells ∘ j) => q.val i)
    (pullback_descendMatchedPk k cells j hj hne p)
  exact h

end CellCover

section ExplicitCellCover
variable {ι τ : Type*} (k : ℕ)
variable (sourceCells : ι → Set (E d)) (targetCells : τ → Set (E d))
variable (j : ι → τ) (hj : Function.Surjective j)
variable (hcell : ∀ i, sourceCells i = targetCells (j i))

/-- Pull back along a cell cover with an explicit cell-set identity.
This version avoids assuming that two independently defined geometric
indexings have definitionally equal cell functions. -/
def coverPullbackMatchedPk :
    matchedLocalPk (fun _ : τ => k) targetCells →ₗ[ℝ]
      matchedLocalPk (fun _ : ι => k) sourceCells where
  toFun p := ⟨fun i => p.val (j i), by
    intro i a x hi ha
    exact p.property (j i) (j a) x (hcell i ▸ hi) (hcell a ▸ ha)⟩
  map_add' p q := by apply Subtype.ext; rfl
  map_smul' r p := by apply Subtype.ext; rfl

/-- Actual descent of all polynomials through a surjective cell cover. -/
def coverDescendMatchedPk :
    matchedLocalPk (fun _ : ι => k) sourceCells →ₗ[ℝ]
      matchedLocalPk (fun _ : τ => k) targetCells where
  toFun p := ⟨fun t => p.val (hj t).choose, by
    intro s t x hs ht
    apply p.property (hj s).choose (hj t).choose x
    · rw [hcell, (hj s).choose_spec]
      exact hs
    · rw [hcell, (hj t).choose_spec]
      exact ht⟩
  map_add' p q := by apply Subtype.ext; rfl
  map_smul' r p := by apply Subtype.ext; rfl

@[simp] theorem coverDescend_coverPullbackMatchedPk
    (p : matchedLocalPk (fun _ : τ => k) targetCells) :
    coverDescendMatchedPk k sourceCells targetCells j hj hcell
      (coverPullbackMatchedPk k sourceCells targetCells j hcell p) = p := by
  apply Subtype.ext
  funext t
  change p.val (j (hj t).choose) = p.val t
  rw [(hj t).choose_spec]

theorem coverPullback_coverDescendMatchedPk
    (hne : ∀ t, (interior (targetCells t)).Nonempty)
    (p : matchedLocalPk (fun _ : ι => k) sourceCells) :
    coverPullbackMatchedPk k sourceCells targetCells j hcell
      (coverDescendMatchedPk k sourceCells targetCells j hj hcell p) = p := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change (p.val (hj (j i)).choose).val = (p.val i).val
  apply totalDegree_eq_of_eqOn_open
    (p.val (hj (j i)).choose).property (p.val i).property
    isOpen_interior (hne (j i))
  intro x hx
  apply p.property (hj (j i)).choose i x
  · rw [hcell, (hj (j i)).choose_spec]
    exact interior_subset hx
  · rw [hcell]
    exact interior_subset hx

/-- Independent cell descriptions may be used without any quotient of
polynomial modes. Nonempty interior proves the chosen descent inverse. -/
def cellCoverMatchedPkEquiv (hne : ∀ t, (interior (targetCells t)).Nonempty) :
    matchedLocalPk (fun _ : τ => k) targetCells ≃ₗ[ℝ]
      matchedLocalPk (fun _ : ι => k) sourceCells where
  toFun := coverPullbackMatchedPk k sourceCells targetCells j hcell
  invFun := coverDescendMatchedPk k sourceCells targetCells j hj hcell
  left_inv := coverDescend_coverPullbackMatchedPk k sourceCells targetCells j hj hcell
  right_inv := coverPullback_coverDescendMatchedPk k sourceCells targetCells j hj hcell hne
  map_add' := (coverPullbackMatchedPk k sourceCells targetCells j hcell).map_add
  map_smul' := (coverPullbackMatchedPk k sourceCells targetCells j hcell).map_smul

@[simp] theorem coverDescendMatchedPk_at_index
    (hne : ∀ t, (interior (targetCells t)).Nonempty)
    (p : matchedLocalPk (fun _ : ι => k) sourceCells) (i : ι) :
    (coverDescendMatchedPk k sourceCells targetCells j hj hcell p).val (j i) = p.val i := by
  exact congrArg (fun q : matchedLocalPk (fun _ : ι => k) sourceCells => q.val i)
    (coverPullback_coverDescendMatchedPk k sourceCells targetCells j hj hcell hne p)

end ExplicitCellCover

end RitzPk
