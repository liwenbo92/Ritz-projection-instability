import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
Actual insertion of one coordinate into a finite permutation.

The inserted coordinate and sequence positions are independent parameters.
The option equivalences construct the permutation and prove its forward and
inverse formulas. Prefix identities cover both sections of the edge-collapse
map and apply also to dimension zero. No project geometry is imported.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement

/-- Insert coordinate `r` at sequence position `q`, preserving the relative
sequence order of all old coordinates. This is an actual permutation. -/
def insertPermutation {d : ℕ} (r q : Fin (d + 1)) (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (d + 1)) :=
  (finSuccEquiv' q).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' r).symm)

@[simp] theorem insertPermutation_apply_inserted {d : ℕ} (r q : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) : insertPermutation r q σ q = r := by
  simp [insertPermutation]

@[simp] theorem insertPermutation_apply_succAbove {d : ℕ} (r q : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    insertPermutation r q σ (q.succAbove i) = r.succAbove (σ i) := by
  simp [insertPermutation]

/-- Inversion exchanges coordinate and sequence insertion positions. -/
theorem insertPermutation_symm {d : ℕ} (r q : Fin (d + 1)) (σ : Equiv.Perm (Fin d)) :
    (insertPermutation r q σ).symm = insertPermutation q r σ.symm := by
  rfl

@[simp] theorem insertPermutation_symm_apply_inserted {d : ℕ} (r q : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) : (insertPermutation r q σ).symm r = q := by
  rw [insertPermutation_symm, insertPermutation_apply_inserted]

@[simp] theorem insertPermutation_symm_apply_succAbove {d : ℕ} (r q : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (insertPermutation r q σ).symm (r.succAbove i) = q.succAbove (σ.symm i) := by
  rw [insertPermutation_symm, insertPermutation_apply_succAbove]

/-- The full option-valued deletion square commutes, without importing or
assuming a project-specific deletion permutation. -/
theorem insertPermutation_option {d : ℕ} (r q : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) (i : Fin (d + 1)) :
    finSuccEquiv' r (insertPermutation r q σ i) =
      Equiv.optionCongr σ (finSuccEquiv' q i) := by
  simp only [insertPermutation, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- The inserted and surviving-coordinate formulas uniquely determine the
constructed permutation. These are characterization hypotheses, not inputs to
the construction itself. -/
theorem insertPermutation_unique {d : ℕ} (r q : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin (d + 1)))
    (hq : τ q = r) (hs : ∀ i, τ (q.succAbove i) = r.succAbove (σ i)) :
    τ = insertPermutation r q σ := by
  apply Equiv.ext
  intro i
  by_cases hi : i = q
  · subst i
    simpa only [insertPermutation_apply_inserted] using hq
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simpa only [insertPermutation_apply_succAbove] using hs j

/-- Reindexing an inserted tuple by the constructed permutation moves its
inserted entry from coordinate position `r` to sequence position `q`. -/
theorem insertNth_comp_insertPermutation {d : ℕ} {α : Type*} (r q : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) (a : α) (f : Fin d → α) :
    (Fin.insertNth r a f) ∘ insertPermutation r q σ =
      Fin.insertNth q a (f ∘ σ) := by
  ext i
  by_cases hi : i = q
  · subst i
    simp only [Function.comp_apply, insertPermutation_apply_inserted, Fin.insertNth_apply_same]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simp only [Function.comp_apply, insertPermutation_apply_succAbove,
      Fin.insertNth_apply_succAbove]

theorem removeNth_insertPermutation {d : ℕ} (r q : Fin (d + 1))
    (σ : Equiv.Perm (Fin d)) :
    Fin.removeNth q (fun i => insertPermutation r q σ i) =
      fun i => r.succAbove (σ i) := by
  apply funext
  intro i
  exact insertPermutation_apply_succAbove r q σ i

/-- The right section of prefix collapse preserves every old strict-prefix
test. It skips prefix `q`, so the inserted coordinate is on the upper side. -/
theorem succAbove_prefix_castSucc_iff {d : ℕ} (q : Fin (d + 1))
    (i : Fin d) (l : Fin (d + 1)) :
    (q.succAbove i).val < (q.castSucc.succAbove l).val ↔ i.val < l.val := by
  unfold Fin.succAbove
  split_ifs
  all_goals simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *
  all_goals omega

/-- The left section of prefix collapse also preserves every old strict-prefix
test. It skips prefix `q + 1`, so the inserted coordinate is on the lower side. -/
theorem succAbove_prefix_succ_iff {d : ℕ} (q : Fin (d + 1))
    (i : Fin d) (l : Fin (d + 1)) :
    (q.succAbove i).val < (q.succ.succAbove l).val ↔ i.val < l.val := by
  unfold Fin.succAbove
  split_ifs
  all_goals simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *
  all_goals omega

theorem inserted_prefix_castSucc_iff {d : ℕ} (q l : Fin (d + 1)) :
    q.val < (q.castSucc.succAbove l).val ↔ q.val ≤ l.val := by
  unfold Fin.succAbove
  split_ifs
  all_goals simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *
  all_goals omega

theorem inserted_prefix_succ_iff {d : ℕ} (q l : Fin (d + 1)) :
    q.val < (q.succ.succAbove l).val ↔ q.val < l.val := by
  unfold Fin.succAbove
  split_ifs
  all_goals simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *
  all_goals omega

end RitzMain.Geometry.OrderedRefinement
