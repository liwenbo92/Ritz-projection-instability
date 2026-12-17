import RitzMain.Geometry.InsertPermutation
import RitzMain.Geometry.OrderedGridCoverage

/-!
Exact chain and normalized grid-vertex identities for coordinate insertion.

The two sections skip either endpoint of the inserted edge. Every surviving
coordinate has precisely the old strict-prefix test; the new coordinate has
the explicitly displayed zero-one value. No cell-admissibility premise is used.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

theorem chainVertex_insertPermutation_castSucc_section {d : ℕ}
    (r q : Fin (d + 1)) (σ : Equiv.Perm (Fin d)) (l : Fin (d + 1)) :
    chainVertex (insertPermutation r q σ) (q.castSucc.succAbove l) =
      r.insertNth (if q.val ≤ l.val then 1 else 0) (chainVertex σ l) := by
  ext i
  induction i using r.succAboveCases with
  | x => simp only [chainVertex, insertPermutation_symm_apply_inserted,
      Fin.insertNth_apply_same, inserted_prefix_castSucc_iff]
  | p i => simp only [chainVertex, insertPermutation_symm_apply_succAbove,
      Fin.insertNth_apply_succAbove, succAbove_prefix_castSucc_iff]

theorem chainVertex_insertPermutation_succ_section {d : ℕ}
    (r q : Fin (d + 1)) (σ : Equiv.Perm (Fin d)) (l : Fin (d + 1)) :
    chainVertex (insertPermutation r q σ) (q.succ.succAbove l) =
      r.insertNth (if q.val < l.val then 1 else 0) (chainVertex σ l) := by
  ext i
  induction i using r.succAboveCases with
  | x => simp only [chainVertex, insertPermutation_symm_apply_inserted,
      Fin.insertNth_apply_same, inserted_prefix_succ_iff]
  | p i => simp only [chainVertex, insertPermutation_symm_apply_succAbove,
      Fin.insertNth_apply_succAbove, succAbove_prefix_succ_iff]

theorem gridCellBasis_insertPermutation_castSucc_section {d : ℕ}
    (n : ℕ) (hn : 0 < n) (r q : Fin (d + 1)) (b : Fin n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (l : Fin (d + 1)) :
    gridCellBasis n hn (r.insertNth b v) (insertPermutation r q σ)
        (q.castSucc.succAbove l) =
      r.insertNth (((b : ℝ) + (if q.val ≤ l.val then 1 else 0)) / (n : ℝ))
        (gridCellBasis n hn v σ l) := by
  ext i
  induction i using r.succAboveCases with
  | x => simp only [gridCellBasis_apply_coord, Fin.insertNth_apply_same,
      chainVertex, insertPermutation_symm_apply_inserted, inserted_prefix_castSucc_iff]
  | p i => simp only [gridCellBasis_apply_coord, Fin.insertNth_apply_succAbove,
      chainVertex, insertPermutation_symm_apply_succAbove, succAbove_prefix_castSucc_iff]

theorem gridCellBasis_insertPermutation_succ_section {d : ℕ}
    (n : ℕ) (hn : 0 < n) (r q : Fin (d + 1)) (b : Fin n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (l : Fin (d + 1)) :
    gridCellBasis n hn (r.insertNth b v) (insertPermutation r q σ)
        (q.succ.succAbove l) =
      r.insertNth (((b : ℝ) + (if q.val < l.val then 1 else 0)) / (n : ℝ))
        (gridCellBasis n hn v σ l) := by
  ext i
  induction i using r.succAboveCases with
  | x => simp only [gridCellBasis_apply_coord, Fin.insertNth_apply_same,
      chainVertex, insertPermutation_symm_apply_inserted, inserted_prefix_succ_iff]
  | p i => simp only [gridCellBasis_apply_coord, Fin.insertNth_apply_succAbove,
      chainVertex, insertPermutation_symm_apply_succAbove, succAbove_prefix_succ_iff]

end
end RitzMain.Geometry.OrderedRefinement
