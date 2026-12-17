import RitzMain.Geometry.CoordinateOrdering
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
One actual global vertex rank for a finite cell family and its shared faces.

The finite union is ranked once by a finite-type equivalence. Every cell is
then permuted using this same rank. Nonempty common vertex sets are enumerated
by actual increasing index embeddings into both cells. The second embedding is
constructed from the inverse along the second tuple; its order follows from
the common rank. No alignment record or refinement-compatibility premise is used.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {E κ : Type*}

/-- The genuine finite union of all vertices in a finite cell family. -/
def finiteVertexUnion [Fintype κ] {d : ℕ} (u : κ → Fin (d + 1) → E) : Finset E := by
  classical
  exact Finset.univ.biUnion (fun q => Finset.univ.image (u q))

theorem mem_finiteVertexUnion [Fintype κ] {d : ℕ}
    (u : κ → Fin (d + 1) → E) (q : κ) (i : Fin (d + 1)) :
    u q i ∈ finiteVertexUnion u := by
  classical
  change u q i ∈ Finset.univ.biUnion (fun q => Finset.univ.image (u q))
  exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

/-- A single natural rank on the union. Its arbitrary value outside the union
is irrelevant; injectivity is proved on the union itself. -/
def vertexRank (U : Finset E) (x : E) : ℕ := by
  classical
  exact if hx : x ∈ U then (Fintype.equivFin U ⟨x, hx⟩).val else 0

theorem vertexRank_injOn (U : Finset E) : Set.InjOn (vertexRank U) (U : Set E) := by
  classical
  intro x hx y hy h
  change x ∈ U at hx
  change y ∈ U at hy
  change (if hx : x ∈ U then (Fintype.equivFin U ⟨x, hx⟩).val else 0) =
    (if hy : y ∈ U then (Fintype.equivFin U ⟨y, hy⟩).val else 0) at h
  rw [dif_pos hx, dif_pos hy] at h
  exact congrArg Subtype.val ((Fintype.equivFin U).injective (Fin.ext h))

theorem vertexRank_lt_card (U : Finset E) {x : E} (hx : x ∈ U) :
    vertexRank U x < U.card := by
  classical
  change (if hx : x ∈ U then (Fintype.equivFin U ⟨x, hx⟩).val else 0) < U.card
  rw [dif_pos hx]
  simpa only [Fintype.card_coe] using (Fintype.equivFin U ⟨x, hx⟩).isLt

/-- The actual ascending permutation of a tuple by the one supplied global rank. -/
def vertexSortingPermutation {n : ℕ} (U : Finset E) (u : Fin n → E) :
    Equiv.Perm (Fin n) :=
  antitonePermutation (α := OrderDual ℕ) (vertexRank U ∘ u)

theorem vertexSortingPermutation_strictMono {n : ℕ} (U : Finset E) (u : Fin n → E)
    (hu : Function.Injective u) (hmem : ∀ i, u i ∈ U) :
    StrictMono ((vertexRank U ∘ u) ∘ vertexSortingPermutation U u) := by
  have hmono : Monotone ((vertexRank U ∘ u) ∘ vertexSortingPermutation U u) :=
    antitone_comp_antitonePermutation (α := OrderDual ℕ) (vertexRank U ∘ u)
  have hinju : Function.Injective (vertexRank U ∘ u) := by
    intro i j h
    exact hu (vertexRank_injOn U (hmem i) (hmem j) h)
  have hinj := hinju.comp (vertexSortingPermutation U u).injective
  intro i j hij
  exact lt_of_le_of_ne (hmono hij.le) (fun heq => hij.ne (hinj heq))

theorem vertexSortingPermutation_range {n : ℕ} (U : Finset E) (u : Fin n → E) :
    range (u ∘ vertexSortingPermutation U u) = range u := by
  ext x
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨vertexSortingPermutation U u i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨(vertexSortingPermutation U u).symm i,
      by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩

def globalVertexPermutation [Fintype κ] {d : ℕ}
    (u : κ → Fin (d + 1) → E) (q : κ) : Equiv.Perm (Fin (d + 1)) :=
  vertexSortingPermutation (finiteVertexUnion u) (u q)

theorem globalVertexPermutation_strictMono [Fintype κ] {d : ℕ}
    (u : κ → Fin (d + 1) → E) (hu : ∀ q, Function.Injective (u q)) (q : κ) :
    StrictMono ((vertexRank (finiteVertexUnion u) ∘ u q) ∘ globalVertexPermutation u q) :=
  vertexSortingPermutation_strictMono _ _ (hu q) (mem_finiteVertexUnion u q)

/-- One rank is selected for the entire finite family before all local
permutations, rather than sorting by independent cell orders. -/
theorem exists_global_vertex_order [Fintype κ] {d : ℕ}
    (u : κ → Fin (d + 1) → E) (hu : ∀ q, Function.Injective (u q)) :
    ∃ ρ : E → ℕ, Set.InjOn ρ (finiteVertexUnion u : Set E) ∧
      ∃ σ : κ → Equiv.Perm (Fin (d + 1)), ∀ q, StrictMono ((ρ ∘ u q) ∘ σ q) := by
  refine ⟨vertexRank (finiteVertexUnion u), vertexRank_injOn _, globalVertexPermutation u, ?_⟩
  exact globalVertexPermutation_strictMono u hu

/-- The actual common-index subset of the first tuple. -/
def commonVertexIndices {d e : ℕ} (u : Fin (d + 1) → E) (v : Fin (e + 1) → E) :
    Finset (Fin (d + 1)) := by
  classical
  exact Finset.univ.filter (fun i => u i ∈ range v)

theorem commonVertexIndices_nonempty {d e : ℕ}
    (u : Fin (d + 1) → E) (v : Fin (e + 1) → E)
    (hcommon : (range u ∩ range v).Nonempty) : (commonVertexIndices u v).Nonempty := by
  classical
  obtain ⟨x, ⟨⟨i, hi⟩, hv⟩⟩ := hcommon
  refine ⟨i, ?_⟩
  change i ∈ Finset.univ.filter (fun i => u i ∈ range v)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa only [hi] using hv⟩

/-- Two tuples increasing for one common rank have actual matching ordered
embeddings enumerating their entire nonempty physical vertex intersection.
The embeddings are constructed, not alignment witnesses taken as inputs. -/
theorem exists_shared_ordered_face_embeddings {d e : ℕ} (ρ : E → ℕ)
    (u : Fin (d + 1) → E) (v : Fin (e + 1) → E)
    (hu : StrictMono (ρ ∘ u)) (hv : StrictMono (ρ ∘ v))
    (hcommon : (range u ∩ range v).Nonempty) :
    ∃ m : ℕ, ∃ η : Fin (m + 1) ↪o Fin (d + 1),
      ∃ θ : Fin (m + 1) ↪o Fin (e + 1),
        (∀ i, u (η i) = v (θ i)) ∧
          range (fun i => u (η i)) = range u ∩ range v := by
  classical
  let I := commonVertexIndices u v
  have hI : I.Nonempty := commonVertexIndices_nonempty u v hcommon
  let m := I.card - 1
  have hm : I.card = m + 1 := by
    have hpos := Finset.card_pos.mpr hI
    dsimp only [m]
    omega
  let η : Fin (m + 1) ↪o Fin (d + 1) := I.orderEmbOfFin hm
  have hη : ∀ i, u (η i) ∈ range v := by
    intro i
    have h := Finset.orderEmbOfFin_mem I hm i
    exact (Finset.mem_filter.mp h).2
  let w : Fin (m + 1) → Fin (e + 1) := fun i => (hη i).choose
  have hw : ∀ i, v (w i) = u (η i) := fun i => (hη i).choose_spec
  have hmono : StrictMono w := by
    intro i j hij
    apply hv.lt_iff_lt.mp
    change ρ (v (w i)) < ρ (v (w j))
    rw [hw i, hw j]
    exact hu (η.strictMono hij)
  let θ : Fin (m + 1) ↪o Fin (e + 1) := OrderEmbedding.ofStrictMono w hmono
  refine ⟨m, η, θ, (fun i => (hw i).symm), ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨mem_range_self (η i), hη i⟩
  · rintro ⟨⟨i, hi⟩, hxv⟩
    have hiI : i ∈ I := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ i, by simpa only [hi] using hxv⟩
    have hirange : i ∈ range η := by
      rw [show range η = (I : Set (Fin (d + 1))) from Finset.range_orderEmbOfFin I hm]
      exact hiI
    obtain ⟨j, hj⟩ := hirange
    exact ⟨j, (congrArg u hj).trans hi⟩

end
end RitzMain.Geometry.OrderedRefinement
