import RitzMain.Geometry.GlobalVertexOrder
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.Analysis.Convex.Hull

/-!
Actual affine macro bases ordered by one global physical vertex rank.

The rank is selected on the finite union of all supplied vertices, before any
refinement resolution is mentioned. Reindexing uses the inverse permutation so
the new vertex at i is the original vertex at the sorting permutation of i.
Common ordered-face embeddings are then constructed from this one rank.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {κ E : Type*} [Fintype κ] [AddCommGroup E] [Module ℝ E] {d : ℕ}

/-- One natural rank on the actual global finite vertex union. -/
def macroVertexRank (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) : E → ℕ :=
  vertexRank (finiteVertexUnion (fun q i => bases q i))

theorem macroVertexRank_injOn (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) :
    Set.InjOn (macroVertexRank bases)
      (finiteVertexUnion (fun q i => bases q i) : Set E) :=
  vertexRank_injOn _

/-- Reindex each genuine basis using the same global physical vertex rank. -/
def globallyOrderedBases (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) :
    κ → AffineBasis (Fin (d + 1)) ℝ E :=
  fun q => (bases q).reindex (globalVertexPermutation (fun q i => bases q i) q).symm

@[simp] theorem globallyOrderedBases_apply
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) (q : κ) (i : Fin (d + 1)) :
    globallyOrderedBases bases q i =
      bases q (globalVertexPermutation (fun q i => bases q i) q i) := by
  simp only [globallyOrderedBases, AffineBasis.reindex_apply, Equiv.symm_symm]

theorem globallyOrderedBases_range
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) (q : κ) :
    range (globallyOrderedBases bases q) = range (bases q) := by
  change range (bases q ∘ (globalVertexPermutation (fun q i => bases q i) q).symm.symm) = _
  exact (globalVertexPermutation (fun q i => bases q i) q).surjective.range_comp _

theorem globallyOrderedBases_strictMono
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) (q : κ) :
    StrictMono (macroVertexRank bases ∘ globallyOrderedBases bases q) := by
  simpa only [Function.comp_def, macroVertexRank, globallyOrderedBases_apply] using
    globalVertexPermutation_strictMono (fun q i => bases q i)
      (fun q => (bases q).ind.injective) q

/-- Sorting changes neither the actual vertex union nor the common rank on it. -/
theorem globallyOrderedBases_finiteVertexUnion
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) :
    finiteVertexUnion (fun q i => globallyOrderedBases bases q i) =
      finiteVertexUnion (fun q i => bases q i) := by
  classical
  unfold finiteVertexUnion
  apply Finset.biUnion_congr rfl
  intro q _
  apply Finset.coe_injective
  simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
    globallyOrderedBases_range bases q

theorem macroVertexRank_globallyOrderedBases
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) :
    macroVertexRank (globallyOrderedBases bases) = macroVertexRank bases := by
  unfold macroVertexRank
  rw [globallyOrderedBases_finiteVertexUnion]

/-- The supplied original macro intersection identity is preserved exactly
because each reindexing preserves its literal physical vertex range. -/
theorem globallyOrderedBases_inter
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (hcell : ∀ q r, convexHull ℝ (range (bases q)) ∩ convexHull ℝ (range (bases r)) =
      convexHull ℝ (range (bases q) ∩ range (bases r))) (q r : κ) :
    convexHull ℝ (range (globallyOrderedBases bases q)) ∩
        convexHull ℝ (range (globallyOrderedBases bases r)) =
      convexHull ℝ (range (globallyOrderedBases bases q) ∩
        range (globallyOrderedBases bases r)) := by
  simpa only [globallyOrderedBases_range] using hcell q r

theorem globallyOrderedBases_shared_ordered_face_embeddings
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) (q r : κ)
    (hcommon : (range (globallyOrderedBases bases q) ∩
      range (globallyOrderedBases bases r)).Nonempty) :
    ∃ m : ℕ, ∃ η : Fin (m + 1) ↪o Fin (d + 1),
      ∃ θ : Fin (m + 1) ↪o Fin (d + 1),
        (∀ i, globallyOrderedBases bases q (η i) = globallyOrderedBases bases r (θ i)) ∧
          range (fun i => globallyOrderedBases bases q (η i)) =
            range (globallyOrderedBases bases q) ∩ range (globallyOrderedBases bases r) :=
  exists_shared_ordered_face_embeddings (macroVertexRank bases)
    (globallyOrderedBases bases q) (globallyOrderedBases bases r)
    (globallyOrderedBases_strictMono bases q) (globallyOrderedBases_strictMono bases r) hcommon

/-- The same constructed embeddings enumerate the unchanged original
physical intersection; no chosen alignment is an input. -/
theorem globallyOrderedBases_shared_ordered_face_embeddings_original
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) (q r : κ)
    (hcommon : (range (bases q) ∩ range (bases r)).Nonempty) :
    ∃ m : ℕ, ∃ η : Fin (m + 1) ↪o Fin (d + 1),
      ∃ θ : Fin (m + 1) ↪o Fin (d + 1),
        (∀ i, globallyOrderedBases bases q (η i) = globallyOrderedBases bases r (θ i)) ∧
          range (fun i => globallyOrderedBases bases q (η i)) = range (bases q) ∩ range (bases r) := by
  have hsorted : (range (globallyOrderedBases bases q) ∩
      range (globallyOrderedBases bases r)).Nonempty := by
    simpa only [globallyOrderedBases_range] using hcommon
  obtain ⟨m, η, θ, hmatch, hrange⟩ :=
    globallyOrderedBases_shared_ordered_face_embeddings bases q r hsorted
  refine ⟨m, η, θ, hmatch, ?_⟩
  simpa only [globallyOrderedBases_range] using hrange

end
end RitzMain.Geometry.OrderedRefinement
