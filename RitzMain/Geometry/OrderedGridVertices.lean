import RitzMain.Geometry.ChainSimplexBasis
import RitzMain.Geometry.CoordinateOrdering
import RitzMain.Geometry.CubeGridCoordinates

/-!
Actual ordered-grid chain vertices preserve the cumulative coordinate order.

Within one equal-base block, the fractions are ordered by the original
coordinates. Stable sorting resolves equal fractions in the original index
order. Across different bases the integral gap absorbs any zero-one increment.
No box, generic-position, vertex-order, or conformity premise is assumed.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement

/-- A stable descending sort places an earlier index first whenever its key is
at least the later key, including equality of the keys. -/
theorem antitonePermutation_symm_le_of_key_le {d : ℕ} {α : Type*} [LinearOrder α]
    (key : Fin d → α) {i j : Fin d} (hij : i ≤ j) (hkey : key j ≤ key i) :
    (antitonePermutation key).symm i ≤ (antitonePermutation key).symm j := by
  by_contra h
  have hr : (antitonePermutation key).symm j < (antitonePermutation key).symm i :=
    lt_of_not_ge h
  have hs : key i ≤ key j := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      antitone_comp_antitonePermutation key hr.le
  have heq : key (antitonePermutation key ((antitonePermutation key).symm j)) =
      key (antitonePermutation key ((antitonePermutation key).symm i)) := by
    simpa only [Equiv.apply_symm_apply] using le_antisymm hkey hs
  have ht := antitonePermutation_tie key _ _ hr heq
  have hji : j < i := by simpa only [Equiv.apply_symm_apply] using ht
  exact (not_lt_of_ge hij) hji

/-- Each zero-one chain prefix respects any original index pair whose keys are
already in descending order. The equal-key case uses the stable tie property. -/
theorem chainVertex_le_of_key_order {d : ℕ} {α : Type*} [LinearOrder α]
    (key : Fin d → α) (k : Fin (d + 1)) {i j : Fin d}
    (hij : i ≤ j) (hkey : key j ≤ key i) :
    chainVertex (antitonePermutation key) k j ≤ chainVertex (antitonePermutation key) k i := by
  have hr := antitonePermutation_symm_le_of_key_le key hij hkey
  by_cases hj : ((antitonePermutation key).symm j).val < k.val
  · have hi : ((antitonePermutation key).symm i).val < k.val := lt_of_le_of_lt hr hj
    simp [chainVertex, hi, hj]
  · simp only [chainVertex, if_neg hj]
    split_ifs <;> norm_num

/-- Every constructed grid-chain vertex is antitone whenever the original
coordinate vector is antitone, without a unit-box hypothesis. -/
theorem ordered_grid_chainVertex_antitone {d : ℕ} (n : ℕ) (hn : 0 < n)
    (x : Fin d → ℝ) (hx : Antitone x) (k : Fin (d + 1)) :
    Antitone (fun j : Fin d => (gridIndex n hn x j : ℝ) +
      chainVertex (antitonePermutation (gridFractionVector n x)) k j) := by
  intro i j hij
  have hbase : gridBase n (x j) ≤ gridBase n (x i) := gridBase_mono n (hx hij)
  change (gridBase n (x j) : ℝ) +
      chainVertex (antitonePermutation (gridFractionVector n x)) k j ≤
    (gridBase n (x i) : ℝ) +
      chainVertex (antitonePermutation (gridFractionVector n x)) k i
  by_cases heq : gridBase n (x j) = gridBase n (x i)
  · have hf : gridFractionVector n x j ≤ gridFractionVector n x i := by
      dsimp only [gridFractionVector, gridFraction]
      rw [heq]
      exact sub_le_sub_right
        (mul_le_mul_of_nonneg_left (hx hij) (Nat.cast_nonneg n)) _
    rw [heq]
    exact add_le_add le_rfl (chainVertex_le_of_key_order (gridFractionVector n x) k hij hf)
  · have hstep : gridBase n (x j) + 1 ≤ gridBase n (x i) := by omega
    have hstep' : (gridBase n (x j) : ℝ) + 1 ≤ (gridBase n (x i) : ℝ) := by
      exact_mod_cast hstep
    simp only [chainVertex]
    split_ifs <;> linarith

end RitzMain.Geometry.OrderedRefinement
