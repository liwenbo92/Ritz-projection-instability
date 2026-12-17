import RitzPk.Interface.MatchedFieldAssembly
import RitzPk.Interface.TraceGauge

/-! # Full fields joined across an actual raw trace

A core and a collar form a trace-matching subspace of their full product.
The equality is of actual boundary functions, before quotienting by any
constant.  Free collar modes and all zero-trace interior modes remain.
The maps below prove the full sum-cell assembly/restriction equivalence.

Zero outer trace is a separate linear kernel.  This file does not identify
that kernel with H01 on an arbitrary actual open set or on a cut domain.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set

section FiberProduct
variable {U V W : Type*}
variable [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup W] [Module ℝ W]

/-- Equality of two raw traces, without a quotient or a selected lift. -/
def rawTraceFiberProduct (left : U →ₗ[ℝ] W) (right : V →ₗ[ℝ] W) :
    Submodule ℝ (U × V) where
  carrier := {p | left p.1 = right p.2}
  zero_mem' := by simp
  add_mem' hp hq := by
    change left (_ + _) = right (_ + _)
    rw [map_add, map_add, hp, hq]
  smul_mem' r p hp := by
    change left (r • _) = right (r • _)
    rw [map_smul, map_smul, hp]

def rawTraceFiberLeft (left : U →ₗ[ℝ] W) (right : V →ₗ[ℝ] W) :
    rawTraceFiberProduct left right →ₗ[ℝ] U where
  toFun p := p.val.1
  map_add' p q := rfl
  map_smul' r p := rfl

def rawTraceFiberRight (left : U →ₗ[ℝ] W) (right : V →ₗ[ℝ] W) :
    rawTraceFiberProduct left right →ₗ[ℝ] V where
  toFun p := p.val.2
  map_add' p q := rfl
  map_smul' r p := rfl

theorem rawTraceFiber_match (left : U →ₗ[ℝ] W) (right : V →ₗ[ℝ] W)
    (p : rawTraceFiberProduct left right) :
    left (rawTraceFiberLeft left right p) = right (rawTraceFiberRight left right p) :=
  p.property

/-- An outer trace condition is imposed only on the collar component.
It is not a second constraint on the inner raw trace. -/
def rawTraceFiberOuterKernel {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (left : U →ₗ[ℝ] W) (right : V →ₗ[ℝ] W) (outer : V →ₗ[ℝ] Z) :
    Submodule ℝ (rawTraceFiberProduct left right) :=
  LinearMap.ker (outer.comp (rawTraceFiberRight left right))

end FiberProduct

section MatchedPair
variable {d : ℕ} {ι κ : Type*}
variable (leftDegree : ι → ℕ) (rightDegree : κ → ℕ)
variable (leftCells : ι → Set (E d)) (rightCells : κ → Set (E d))
variable (B : Set (E d)) (leftAt : B → ι) (rightAt : B → κ)

abbrev collarFieldPair :=
  rawTraceFiberProduct (U := matchedLocalPk leftDegree leftCells)
    (V := matchedLocalPk rightDegree rightCells) (W := B → ℝ)
    (fullTrace leftDegree leftCells B leftAt)
    (fullTrace rightDegree rightCells B rightAt)

variable (leftIncident : ∀ x : B, x.val ∈ leftCells (leftAt x))
variable (rightIncident : ∀ x : B, x.val ∈ rightCells (rightAt x))
variable (meetBoundary : ∀ i j x,
  x ∈ leftCells i → x ∈ rightCells j → x ∈ B)

include leftIncident rightIncident meetBoundary in
/-- Raw trace equality implies matching at every actual cross-cell point.
The two within-component matching laws transport the trace from the
selected incident cells to the arbitrary cells being glued. -/
theorem collarFieldPair_cross
    (p : collarFieldPair leftDegree rightDegree leftCells rightCells B leftAt rightAt)
    (i : ι) (j : κ) (x : E d) (hi : x ∈ leftCells i) (hj : x ∈ rightCells j) :
    (p.val.1.val i).val x = (p.val.2.val j).val x := by
  let b : B := ⟨x,meetBoundary i j x hi hj⟩
  have htrace := congrFun p.property b
  calc
    _ = (p.val.1.val (leftAt b)).val b.val :=
      p.val.1.property i (leftAt b) x hi (leftIncident b)
    _ = (p.val.2.val (rightAt b)).val b.val := htrace
    _ = (p.val.2.val j).val x :=
      p.val.2.property (rightAt b) j x (rightIncident b) hj

/-- Assemble a core/collar pair into all sum-indexed cell polynomials. -/
def assembleCollarFields :
    collarFieldPair leftDegree rightDegree leftCells rightCells B leftAt rightAt →ₗ[ℝ]
      matchedLocalPk (Sum.elim leftDegree rightDegree) (Sum.elim leftCells rightCells) where
  toFun p := ⟨(fun a => match a with
    | Sum.inl i => p.val.1.val i
    | Sum.inr i => p.val.2.val i), by
    intro a b x ha hb
    cases a with
    | inl i =>
      cases b with
      | inl j => exact p.val.1.property i j x ha hb
      | inr j =>
        exact collarFieldPair_cross leftDegree rightDegree leftCells rightCells
            B leftAt rightAt leftIncident rightIncident meetBoundary p i j x ha hb
    | inr i =>
      cases b with
      | inl j =>
        exact (collarFieldPair_cross leftDegree rightDegree leftCells rightCells
            B leftAt rightAt leftIncident rightIncident meetBoundary p j i x hb ha).symm
      | inr j => exact p.val.2.property i j x ha hb⟩
  map_add' p q := by
    apply Subtype.ext
    funext a
    cases a <;> rfl
  map_smul' r p := by
    apply Subtype.ext
    funext a
    cases a <;> rfl

/-- Restrict a full sum-cell field to both complete components.  The
actual incident cells prove its raw traces agree at every boundary point. -/
def restrictCollarFields :
    matchedLocalPk (Sum.elim leftDegree rightDegree) (Sum.elim leftCells rightCells) →ₗ[ℝ]
      collarFieldPair leftDegree rightDegree leftCells rightCells B leftAt rightAt where
  toFun p := ⟨(⟨fun i => p.val (Sum.inl i), by
      intro i j x hi hj
      exact p.property (Sum.inl i) (Sum.inl j) x hi hj⟩,
    ⟨fun i => p.val (Sum.inr i), by
      intro i j x hi hj
      exact p.property (Sum.inr i) (Sum.inr j) x hi hj⟩), by
    funext x
    exact p.property (Sum.inl (leftAt x)) (Sum.inr (rightAt x)) x.val
      (leftIncident x) (rightIncident x)⟩
  map_add' p q := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Subtype.ext; rfl
  map_smul' r p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Subtype.ext; rfl

@[simp] theorem restrict_assembleCollarFields
    (p : collarFieldPair leftDegree rightDegree leftCells rightCells B leftAt rightAt) :
    restrictCollarFields leftDegree rightDegree leftCells rightCells B leftAt rightAt
      leftIncident rightIncident
      (assembleCollarFields leftDegree rightDegree leftCells rightCells B leftAt rightAt
        leftIncident rightIncident meetBoundary p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext; rfl
  · apply Subtype.ext; rfl

@[simp] theorem assemble_restrictCollarFields
    (p : matchedLocalPk (Sum.elim leftDegree rightDegree) (Sum.elim leftCells rightCells)) :
    assembleCollarFields leftDegree rightDegree leftCells rightCells B leftAt rightAt
      leftIncident rightIncident meetBoundary
      (restrictCollarFields leftDegree rightDegree leftCells rightCells B leftAt rightAt
        leftIncident rightIncident p) = p := by
  apply Subtype.ext
  funext a
  cases a <;> rfl

/-- A proved equivalence, not a record postulating reconstruction.
Its left side is a raw-trace fiber product of complete field spaces. -/
def collarFieldPairEquiv :
    collarFieldPair leftDegree rightDegree leftCells rightCells B leftAt rightAt ≃ₗ[ℝ]
      matchedLocalPk (Sum.elim leftDegree rightDegree) (Sum.elim leftCells rightCells) where
  toFun := assembleCollarFields leftDegree rightDegree leftCells rightCells
    B leftAt rightAt leftIncident rightIncident meetBoundary
  invFun := restrictCollarFields leftDegree rightDegree leftCells rightCells
    B leftAt rightAt leftIncident rightIncident
  left_inv := restrict_assembleCollarFields leftDegree rightDegree leftCells rightCells
    B leftAt rightAt leftIncident rightIncident meetBoundary
  right_inv := assemble_restrictCollarFields leftDegree rightDegree leftCells rightCells
    B leftAt rightAt leftIncident rightIncident meetBoundary
  map_add' := (assembleCollarFields leftDegree rightDegree leftCells rightCells
    B leftAt rightAt leftIncident rightIncident meetBoundary).map_add
  map_smul' := (assembleCollarFields leftDegree rightDegree leftCells rightCells
    B leftAt rightAt leftIncident rightIncident meetBoundary).map_smul

@[simp] theorem assembleCollarFields_left
    (p : collarFieldPair leftDegree rightDegree leftCells rightCells B leftAt rightAt) (i : ι) :
    (assembleCollarFields leftDegree rightDegree leftCells rightCells B leftAt rightAt
      leftIncident rightIncident meetBoundary p).val (Sum.inl i) = p.val.1.val i := rfl

@[simp] theorem assembleCollarFields_right
    (p : collarFieldPair leftDegree rightDegree leftCells rightCells B leftAt rightAt) (i : κ) :
    (assembleCollarFields leftDegree rightDegree leftCells rightCells B leftAt rightAt
      leftIncident rightIncident meetBoundary p).val (Sum.inr i) = p.val.2.val i := rfl

/-- The assembled outer trace is literally the collar's raw trace.
The core's constants and cap kernels have not been independently fixed. -/
theorem assembleCollarFields_outerTrace (O : Set (E d)) (outerAt : O → κ)
    (p : collarFieldPair leftDegree rightDegree leftCells rightCells B leftAt rightAt) :
    fullTrace (Sum.elim leftDegree rightDegree) (Sum.elim leftCells rightCells)
      O (fun x => Sum.inr (outerAt x))
      (assembleCollarFields leftDegree rightDegree leftCells rightCells B leftAt rightAt
        leftIncident rightIncident meetBoundary p) =
      fullTrace rightDegree rightCells O outerAt p.val.2 := rfl

end MatchedPair

section ConstantDegree
variable {d : ℕ} {ι κ : Type*} (k : ℕ)
variable (leftCells : ι → Set (E d)) (rightCells : κ → Set (E d))

/-- The two equal degree expressions are converted by the identity on
each actual polynomial, not by relying on reduction of `Sum.elim` on an
unknown sum index. -/
def constantSumDegreeEquiv :
    matchedLocalPk (Sum.elim (fun _ : ι => k) (fun _ : κ => k))
      (Sum.elim leftCells rightCells) ≃ₗ[ℝ]
    matchedLocalPk (fun _ : Sum ι κ => k) (Sum.elim leftCells rightCells) where
  toFun p := ⟨(fun a => match a with
    | Sum.inl i => p.val (Sum.inl i)
    | Sum.inr i => p.val (Sum.inr i)), by
    intro a b x ha hb
    cases a <;> cases b <;> exact p.property _ _ x ha hb⟩
  invFun p := ⟨(fun a => match a with
    | Sum.inl i => p.val (Sum.inl i)
    | Sum.inr i => p.val (Sum.inr i)), by
    intro a b x ha hb
    cases a <;> cases b <;> exact p.property _ _ x ha hb⟩
  left_inv p := by
    apply Subtype.ext
    funext a
    cases a <;> rfl
  right_inv p := by
    apply Subtype.ext
    funext a
    cases a <;> rfl
  map_add' p q := by
    apply Subtype.ext
    funext a
    cases a <;> rfl
  map_smul' r p := by
    apply Subtype.ext
    funext a
    cases a <;> rfl

def constantCollarFieldPairEquiv
    (B : Set (E d)) (leftAt : B → ι) (rightAt : B → κ)
    (leftIncident : ∀ x : B, x.val ∈ leftCells (leftAt x))
    (rightIncident : ∀ x : B, x.val ∈ rightCells (rightAt x))
    (meetBoundary : ∀ i j x, x ∈ leftCells i → x ∈ rightCells j → x ∈ B) :
    collarFieldPair (fun _ : ι => k) (fun _ : κ => k)
      leftCells rightCells B leftAt rightAt ≃ₗ[ℝ]
      matchedLocalPk (fun _ : Sum ι κ => k) (Sum.elim leftCells rightCells) :=
  (collarFieldPairEquiv _ _ leftCells rightCells B leftAt rightAt
    leftIncident rightIncident meetBoundary).trans
      (constantSumDegreeEquiv k leftCells rightCells)

end ConstantDegree

end RitzPk
