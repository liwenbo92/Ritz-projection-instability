import Mathlib.Order.Fin.Tuple
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Hom.Set
import Mathlib.Tactic

/-!
Actual factorization of finite ordered vertex inclusions.

An index missed by an order embedding can be deleted using the installed
order isomorphism whose underlying equivalence is `finSuccAboveEquiv`.
Finite cardinality supplies a missed index in the strict-dimension case;
same-size order embeddings are proved to be the identity. These are only
finite combinatorial ingredients, with no geometry or compatibility premise.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

/-- Delete an actually missed index from the codomain of an order embedding.
The construction preserves and reflects order, rather than choosing a factor
from an assumed existence statement. -/
def deleteFaceOrderEmbedding {m d : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 2)) (r : Fin (d + 2))
    (hmiss : ∀ i, η i ≠ r) : Fin (m + 1) ↪o Fin (d + 1) where
  toFun i := (finSuccAboveOrderIso r).symm ⟨η i, hmiss i⟩
  inj' i j h := η.injective
    (congrArg Subtype.val ((finSuccAboveOrderIso r).symm.injective h))
  map_rel_iff' := by
    intro i j
    exact (finSuccAboveOrderIso r).symm.le_iff_le.trans η.le_iff_le

theorem deleteFaceOrderEmbedding_succAbove {m d : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 2)) (r : Fin (d + 2))
    (hmiss : ∀ i, η i ≠ r) (i : Fin (m + 1)) :
    r.succAbove (deleteFaceOrderEmbedding η r hmiss i) = η i := by
  change ((finSuccAboveOrderIso r)
    ((finSuccAboveOrderIso r).symm ⟨η i, hmiss i⟩)).val = η i
  simp only [OrderIso.apply_symm_apply]

theorem deleteFaceOrderEmbedding_comp_succAbove {m d : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 2)) (r : Fin (d + 2))
    (hmiss : ∀ i, η i ≠ r) :
    (deleteFaceOrderEmbedding η r hmiss).comp (Fin.succAboveOrderEmb r) = η := by
  apply DFunLike.ext
  intro i
  exact deleteFaceOrderEmbedding_succAbove η r hmiss i

/-- The actual injective finite map supplies the cardinality bound. -/
theorem finOrderEmbedding_card_le {a b : ℕ} (η : Fin a ↪o Fin b) : a ≤ b := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective η η.injective

theorem faceOrderEmbedding_dimension_le {m d : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 1)) : m ≤ d := by
  have h := finOrderEmbedding_card_le η
  omega

/-- A strict dimension deficit forces an actual omitted codomain index. -/
theorem exists_missing_face_index {m d : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 2)) (h : m < d + 1) :
    ∃ r : Fin (d + 2), ∀ i, η i ≠ r := by
  classical
  by_contra hnone
  push_neg at hnone
  have hsurj : Function.Surjective η := hnone
  have hcard := Fintype.card_le_of_surjective η hsurj
  simp only [Fintype.card_fin] at hcard
  omega

/-- An order embedding of a finite chain into itself is pointwise the identity,
including the empty chain. Surjectivity is proved from finite injectivity. -/
theorem finOrderEmbedding_apply_eq {n : ℕ} (η : Fin n ↪o Fin n) (i : Fin n) : η i = i := by
  let e : Fin n ≃o Fin n := StrictMono.orderIsoOfSurjective
    (fun j => η j) η.strictMono (Finite.surjective_of_injective η.injective)
  exact Fin.ext (Fin.coe_orderIso_apply e i)

theorem finOrderEmbedding_eq_id {n : ℕ} (η : Fin n ↪o Fin n) :
    η = OrderEmbedding.id (Fin n) := by
  apply DFunLike.ext
  intro i
  exact finOrderEmbedding_apply_eq η i

/-- Every strict-dimension ordered vertex inclusion factors through a canonical
single-index omission, using the explicitly constructed deletion embedding. -/
theorem exists_faceOrderEmbedding_factorization {m d : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 2)) (h : m < d + 1) :
    ∃ r : Fin (d + 2), ∃ hmiss : ∀ i, η i ≠ r,
      (deleteFaceOrderEmbedding η r hmiss).comp (Fin.succAboveOrderEmb r) = η := by
  obtain ⟨r, hmiss⟩ := exists_missing_face_index η h
  exact ⟨r, hmiss, deleteFaceOrderEmbedding_comp_succAbove η r hmiss⟩

end
end RitzMain.Geometry.OrderedRefinement
