import RitzMain.Geometry.GridCellAdmissibility
import RitzMain.Geometry.CoordinateInsertion
import RitzMain.Geometry.InsertPermutation

/-!
Actual admissible cell lifts for the three canonical ordered-simplex facets.

Each integer base and permutation is constructed explicitly. Antitonicity of
the base and the order of inverse ranks within equal-base blocks follow from
the old cell's checked criterion. The new duplicate is after the old coordinate
in both natural coordinate order and permutation order. No face-map or mesh
compatibility property is assumed or concluded here.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

def leadingGridBase {d : ℕ} (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) :
    Fin (d + 1) → Fin n :=
  Fin.insertNth 0 ⟨n - 1, by omega⟩ v

def trailingGridBase {d : ℕ} (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) :
    Fin (d + 1) → Fin n :=
  Fin.insertNth (Fin.last d) ⟨0, hn⟩ v

def duplicateGridBase {d n : ℕ} (j : Fin d) (v : Fin d → Fin n) :
    Fin (d + 1) → Fin n :=
  Fin.insertNth j.succ (v j) v

def leadingGridPermutation {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (d + 1)) :=
  insertPermutation 0 0 σ

def trailingGridPermutation {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (d + 1)) :=
  insertPermutation (Fin.last d) (Fin.last d) σ

def duplicateGridPermutation {d : ℕ} (j : Fin d) (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (d + 1)) :=
  insertPermutation j.succ (σ.symm j).succ σ

/-- Equal-entry rank order is preserved by an actual insertion when the new
rank is ordered with the old coordinates on either side of the insertion slot. -/
theorem equalBaseRankOrder_insertPermutation {d : ℕ} {α : Type*}
    (r q : Fin (d + 1)) (a : α) (v : Fin d → α) (σ : Equiv.Perm (Fin d))
    (hrank : ∀ i j : Fin d, i ≤ j → v i = v j → σ.symm i ≤ σ.symm j)
    (hleft : ∀ i, r.succAbove i ≤ r → v i = a → q.succAbove (σ.symm i) ≤ q)
    (hright : ∀ i, r ≤ r.succAbove i → a = v i → q ≤ q.succAbove (σ.symm i)) :
    ∀ i j : Fin (d + 1), i ≤ j →
      (Fin.insertNth r a v : Fin (d + 1) → α) i =
        (Fin.insertNth r a v : Fin (d + 1) → α) j →
        (insertPermutation r q σ).symm i ≤ (insertPermutation r q σ).symm j := by
  intro i j hij heq
  induction i using r.succAboveCases with
  | x =>
    induction j using r.succAboveCases with
    | x => exact le_rfl
    | p j =>
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at heq
      simpa only [insertPermutation_symm_apply_inserted,
        insertPermutation_symm_apply_succAbove] using hright j hij heq
  | p i =>
    induction j using r.succAboveCases with
    | x =>
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at heq
      simpa only [insertPermutation_symm_apply_inserted,
        insertPermutation_symm_apply_succAbove] using hleft i hij heq
    | p j =>
      simp only [Fin.insertNth_apply_succAbove] at heq
      have h := hrank i j (Fin.succAbove_le_succAbove_iff.mp hij) heq
      simpa only [insertPermutation_symm_apply_succAbove] using
        (Fin.strictMono_succAbove q).monotone h

/-- Inserting the maximal integer base and the first permutation entry gives
an actual admissible upper cell, including at resolution one. -/
theorem orderedCellAdmissible_leadingGridBase {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
    (hadm : orderedCellAdmissible n hn v σ) :
    orderedCellAdmissible n hn (leadingGridBase n hn v) (leadingGridPermutation σ) := by
  obtain ⟨hbase, hrank⟩ := (orderedCellAdmissible_iff_base_rank_order n hn v σ).mp hadm
  apply (orderedCellAdmissible_iff_base_rank_order n hn _ _).mpr
  constructor
  · apply antitone_insertNth_zero _ v hbase
    intro i
    change (v i).val ≤ n - 1
    have hi := (v i).isLt
    omega
  · apply equalBaseRankOrder_insertPermutation 0 0 _ v σ hrank
    · intro i hi _
      have hbad : i.val + 1 ≤ 0 := hi
      omega
    · intro i _ _
      exact Fin.zero_le _

/-- Inserting the zero integer base and the last permutation entry gives an
actual admissible upper cell. -/
theorem orderedCellAdmissible_trailingGridBase {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
    (hadm : orderedCellAdmissible n hn v σ) :
    orderedCellAdmissible n hn (trailingGridBase n hn v) (trailingGridPermutation σ) := by
  obtain ⟨hbase, hrank⟩ := (orderedCellAdmissible_iff_base_rank_order n hn v σ).mp hadm
  apply (orderedCellAdmissible_iff_base_rank_order n hn _ _).mpr
  constructor
  · exact antitone_insertNth_last _ v hbase (fun i => (show 0 ≤ (v i).val from Nat.zero_le _))
  · apply equalBaseRankOrder_insertPermutation (Fin.last d) (Fin.last d) _ v σ hrank
    · intro i _ _
      exact Fin.le_last _
    · intro i hi _
      have hbad : d ≤ i.val := by
        simpa only [Fin.succAbove_last, Fin.val_last, Fin.val_castSucc,
          Fin.le_iff_val_le_val] using hi
      omega

/-- Duplicate immediately after the same old coordinate in both orders. The
equal-base criterion supplies the needed inverse-rank inequalities on both sides. -/
theorem orderedCellAdmissible_duplicateGridBase {d : ℕ} (j : Fin d)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
    (hadm : orderedCellAdmissible n hn v σ) :
    orderedCellAdmissible n hn (duplicateGridBase j v) (duplicateGridPermutation j σ) := by
  obtain ⟨hbase, hrank⟩ := (orderedCellAdmissible_iff_base_rank_order n hn v σ).mp hadm
  apply (orderedCellAdmissible_iff_base_rank_order n hn _ _).mpr
  constructor
  · exact antitone_insertNth_duplicate j v hbase
  · apply equalBaseRankOrder_insertPermutation j.succ (σ.symm j).succ (v j) v σ hrank
    · intro i hi heq
      have hlt : j.succ.succAbove i < j.succ :=
        lt_of_le_of_ne hi (Fin.succAbove_ne _ _)
      have hij : i ≤ j :=
        Fin.succ_le_succ_iff.mp ((Fin.succAbove_lt_iff_succ_le _ _).mp hlt)
      have hr := hrank i j hij heq
      exact ((Fin.succAbove_lt_iff_succ_le _ _).mpr
        (Fin.succ_le_succ_iff.mpr hr)).le
    · intro i hi heq
      have hlt : j.succ < j.succ.succAbove i :=
        lt_of_le_of_ne hi (Ne.symm (Fin.succAbove_ne _ _))
      have hji : j < i := by
        have h := (Fin.lt_succAbove_iff_le_castSucc _ _).mp hlt
        change j.val + 1 ≤ i.val at h
        exact h
      have hrle := hrank j i hji.le heq
      have hrne : σ.symm j ≠ σ.symm i := fun h => hji.ne (σ.symm.injective h)
      have hrlt : σ.symm j < σ.symm i := lt_of_le_of_ne hrle hrne
      have hpos : (σ.symm j).succ ≤ (σ.symm i).castSucc := by
        change (σ.symm j).val + 1 ≤ (σ.symm i).val
        exact hrlt
      exact ((Fin.lt_succAbove_iff_le_castSucc _ _).mpr hpos).le

end
end RitzMain.Geometry.OrderedRefinement
