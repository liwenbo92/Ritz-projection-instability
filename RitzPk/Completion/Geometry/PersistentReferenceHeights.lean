import RitzPk.Completion.Geometry.PersistentReferenceOrder
import RitzPk.Completion.Core.CompatibleNodalAssembly

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement Set FixedChart
open scoped Classical BigOperators

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The physical height is assembled from actual compatible affine
reference pieces, not from a newly selected vertex ranking. -/
def height (R : FixedRealization D) (O : Order R.mesh) : E d → ℝ :=
  CompatibleNodal.interpolant R.mesh O.rank

def referenceHeight (M : MappedMesh D) (O : Order M) (i : Fin M.n) : E d →ᵃ[ℝ] ℝ :=
  CompatibleNodal.referencePiece M O.rank i

theorem height_on_cell (R : FixedRealization D) (O : Order R.mesh)
    (i : Fin R.mesh.n) {x : E d} (hx : x∈(R.mesh.T i).cell) :
    height R O x=referenceHeight R.mesh O i ((R.mesh.T i).inverse x) :=
  CompatibleNodal.interpolant_on_cell R O.rank i hx

theorem height_pullback (R : FixedRealization D) (O : Order R.mesh)
    (i : Fin R.mesh.n) {x : E d} (hx : x∈(R.mesh.T i).refCell) :
    height R O ((R.mesh.T i).forward x)=referenceHeight R.mesh O i x := by
  rw [height_on_cell R O i ((R.mesh.T i).mapsForward hx),(R.mesh.T i).leftInverse hx]

theorem height_vertex (R : FixedRealization D) (O : Order R.mesh)
    (i : Fin R.mesh.n) (a : Fin (d+1)) :
    height R O (physicalVertex R.mesh i a)=O.rank (physicalVertex R.mesh i a) := by
  change height R O ((R.mesh.T i).forward (R.mesh.vertices i a))=_
  rw [height_pullback R O i (reference_vertex_mem R.mesh i a)]
  exact CompatibleNodal.referencePiece_vertex R.mesh O.rank i a

theorem referenceHeight_ordered_vertex (M : MappedMesh D) (O : Order M)
    (i : Fin M.n) (a : Fin (d+1)) :
    referenceHeight M O i (orderedReferenceBasis M O i a)=
      O.rank (orderedPhysicalVertex M O i a) := by
  rw [orderedReferenceBasis_apply,orderedPhysicalVertex_apply]
  exact CompatibleNodal.referencePiece_vertex M O.rank i _

/-- Realizing the affine height keeps every cell permutation and every
old vertex value exactly. Later refinements evaluate this actual height. -/
def realizedOrder (R : FixedRealization D) (O : Order R.mesh) : Order R.mesh where
  rank := height R O
  permutation := O.permutation
  strictMono i := by
    simpa only [Function.comp_def,height_vertex] using O.strictMono i

@[simp] theorem realizedOrder_rank (R : FixedRealization D) (O : Order R.mesh) :
    (realizedOrder R O).rank=height R O := rfl

section FiniteExtension
variable {X : Type*}

/-- A finite explicit cap works even if some old vertex heights coincide
on different cells. Such coincidences are harmless and are not changed. -/
def heightCap (U : Finset X) (f : X → ℝ) : ℝ := 1+∑x∈U,|f x|

def extendHeight (U : Finset X) (keep : Set X) (f : X → ℝ) (x : X) : ℝ := by
  classical
  exact if x∈keep then f x else heightCap U f+(vertexRank U x : ℝ)

theorem old_lt_heightCap (U : Finset X) (f : X → ℝ) {x : X} (hx : x∈U) :
    f x<heightCap U f := by
  have hs : |f x|≤∑y∈U,|f y| := Finset.single_le_sum (fun y _=>abs_nonneg (f y)) hx
  have hxabs := le_abs_self (f x)
  dsimp only [heightCap]
  linarith

@[simp] theorem extendHeight_of_mem (U : Finset X) (keep : Set X) (f : X → ℝ)
    {x : X} (hx : x∈keep) : extendHeight U keep f x=f x := by
  simp only [extendHeight,if_pos hx]

@[simp] theorem extendHeight_of_not_mem (U : Finset X) (keep : Set X) (f : X → ℝ)
    {x : X} (hx : x∉keep) :
    extendHeight U keep f x=heightCap U f+(vertexRank U x : ℝ) := by
  simp only [extendHeight,if_neg hx]

/-- Every fresh value lies beyond the entire finite old range, so the
boundary values need not be perturbed to separate new interior values. -/
theorem old_lt_fresh (U : Finset X) (keep : Set X) (f : X → ℝ)
    {x y : X} (hx : x∈U) (hy : y∉keep) :
    f x<extendHeight U keep f y := by
  rw [extendHeight_of_not_mem U keep f hy]
  exact (old_lt_heightCap U f hx).trans_le
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem fresh_injective (U : Finset X) (keep : Set X) (f : X → ℝ) :
    InjOn (extendHeight U keep f) ((U:Set X)\keep) := by
  intro x hx y hy he
  rw [extendHeight_of_not_mem U keep f hx.2,
    extendHeight_of_not_mem U keep f hy.2] at he
  have hreal : (vertexRank U x : ℝ)=(vertexRank U y : ℝ) := add_left_cancel he
  have hnat : vertexRank U x=vertexRank U y := by exact_mod_cast hreal
  exact vertexRank_injOn U hx.1 hy.1 hnat

/-- Prescribed vertices only need distinct heights when they occur in
the same actual new cell. The conclusion supplies its full injectivity. -/
theorem extension_injective_on_cell (U : Finset X) (keep : Set X) (f : X → ℝ)
    {n : ℕ} (v : Fin n → X) (hv : Function.Injective v)
    (hU : ∀ a,v a∈U)
    (hkeep : ∀a b,v a∈keep → v b∈keep → f (v a)=f (v b) → a=b) :
    Function.Injective (extendHeight U keep f ∘ v) := by
  intro a b he
  change extendHeight U keep f (v a)=extendHeight U keep f (v b) at he
  by_cases ha : v a∈keep
  · by_cases hb : v b∈keep
    · rw [extendHeight_of_mem U keep f ha,extendHeight_of_mem U keep f hb] at he
      exact hkeep a b ha hb he
    · rw [extendHeight_of_mem U keep f ha] at he
      exact False.elim ((ne_of_lt (old_lt_fresh U keep f (hU a) hb)) he)
  · by_cases hb : v b∈keep
    · rw [extendHeight_of_mem U keep f hb] at he
      exact False.elim ((ne_of_lt (old_lt_fresh U keep f (hU b) ha)) he.symm)
    · exact hv (fresh_injective U keep f ⟨hU a,ha⟩ ⟨hU b,hb⟩ he)

end FiniteExtension

/-- A concrete boundary/exterior-preserving order on an actual replacement
mesh once its retained boundary-vertex separation has been established. -/
def replacementOrder (M : MappedMesh D) (keep : Set (E d)) (f : E d → ℝ)
    (hkeep : ∀i a b,physicalVertex M i a∈keep → physicalVertex M i b∈keep →
      f (physicalVertex M i a)=f (physicalVertex M i b) → a=b) : Order M :=
  Order.of_rank M (extendHeight (finiteVertexUnion (physicalVertex M)) keep f)
    (fun i=>extension_injective_on_cell _ keep f (physicalVertex M i)
      (physicalVertex_injective M i) (mem_finiteVertexUnion (physicalVertex M) i)
      (hkeep i))

@[simp] theorem replacementOrder_preserves (M : MappedMesh D) (keep : Set (E d))
    (f : E d → ℝ)
    (hkeep : ∀i a b,physicalVertex M i a∈keep → physicalVertex M i b∈keep →
      f (physicalVertex M i a)=f (physicalVertex M i b) → a=b)
    {x : E d} (hx : x∈keep) : (replacementOrder M keep f hkeep).rank x=f x :=
  extendHeight_of_mem _ keep f hx

/-- A geometric kept-vertex containment statement is enough for the
numerical extension. Whole-boundary preservation supplies such statements
for host children; literally retained exterior cells supply them directly. -/
def replacementOrder_of_retained_vertices (R : FixedRealization D) (O : Order R.mesh)
    (M : MappedMesh D) (keep : Set (E d))
    (hkeep : ∀i : Fin M.n,∃j : Fin R.mesh.n,
      ∀a,physicalVertex M i a∈keep →
        physicalVertex M i a∈range (physicalVertex R.mesh j)) : Order M :=
  replacementOrder M keep (height R O) (by
    intro i a b ha hb he
    obtain ⟨j,hj⟩ := hkeep i
    obtain ⟨a',ha'⟩ := hj a ha
    obtain ⟨b',hb'⟩ := hj b hb
    have hheight : O.rank (physicalVertex R.mesh j a')=
        O.rank (physicalVertex R.mesh j b') := by
      rw [←height_vertex R O j a',←height_vertex R O j b',ha',hb']
      exact he
    have hab : physicalVertex M i a=physicalVertex M i b := by
      rw [←ha',←hb']
      exact Order.rank_injOn_vertices R.mesh O j
        (mem_range_self a') (mem_range_self b') hheight
    exact physicalVertex_injective M i hab)

@[simp] theorem replacementOrder_of_retained_vertices_preserves
    (R : FixedRealization D) (O : Order R.mesh) (M : MappedMesh D) (keep : Set (E d))
    (hkeep : ∀i : Fin M.n,∃j : Fin R.mesh.n,
      ∀a,physicalVertex M i a∈keep →
        physicalVertex M i a∈range (physicalVertex R.mesh j))
    {x : E d} (hx : x∈keep) :
    (replacementOrder_of_retained_vertices R O M keep hkeep).rank x=height R O x :=
  replacementOrder_preserves M keep (height R O) _ hx

end RitzPk.Completion.Geometry.PersistentReference
