import Mathlib.Data.Fin.Tuple.Sort

/-!
Actual coordinate-ordering permutations for arbitrary linearly ordered keys.

The installed finite-tuple sorting algorithm is applied to the dual key order.
It constructs a permutation in every dimension, including the empty index type;
no ordering or permutation witness is supplied as a premise. Equal keys retain
the ascending order of their original indices. A lexicographically ordered key
type may be used directly with the generic interface.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement

/-- A genuine permutation sorting the key values in descending order. -/
def antitonePermutation {d : ℕ} {α : Type*} [LinearOrder α] (key : Fin d → α) :
    Equiv.Perm (Fin d) :=
  Tuple.sort (α := OrderDual α) key

/-- Reindexing by the constructed permutation makes the keys antitone. -/
theorem antitone_comp_antitonePermutation {d : ℕ} {α : Type*} [LinearOrder α]
    (key : Fin d → α) : Antitone (key ∘ antitonePermutation key) :=
  Tuple.monotone_sort (α := OrderDual α) key

/-- Equal keys are ordered by their original indices in the constructed permutation. -/
theorem antitonePermutation_tie {d : ℕ} {α : Type*} [LinearOrder α]
    (key : Fin d → α) (i j : Fin d) (hij : i < j)
    (heq : key (antitonePermutation key i) = key (antitonePermutation key j)) :
    antitonePermutation key i < antitonePermutation key j := by
  exact (Tuple.eq_sort_iff (α := OrderDual α) (f := key)
    (σ := antitonePermutation key)).1 rfl |>.2 i j hij heq

/-- Every finite family of linearly ordered keys admits an actual sorting permutation. -/
theorem exists_perm_antitone {d : ℕ} {α : Type*} [LinearOrder α] (key : Fin d → α) :
    ∃ σ : Equiv.Perm (Fin d), Antitone (key ∘ σ) :=
  ⟨antitonePermutation key, antitone_comp_antitonePermutation key⟩

end RitzMain.Geometry.OrderedRefinement
