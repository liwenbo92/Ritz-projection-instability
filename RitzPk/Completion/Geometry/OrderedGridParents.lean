import RitzMain.Geometry.GridCellAdmissibility
import RitzMain.Geometry.GridCellReconstruction
import RitzMain.Geometry.MacroGridComplex

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.OrderedGridParents
open RitzMain.Geometry.OrderedRefinement Set
open scoped Classical

variable {d n m : ℕ}

def coarseBase (hm : 0 < m) (v : Fin d → Fin (n*m)) : Fin d → Fin n :=
  fun j => ⟨(v j).val / m, (Nat.div_lt_iff_lt_mul hm).mpr (v j).isLt⟩

def remainderKey (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d)) : Fin d → ℕ :=
  fun a => (v (σ a)).val % m

def remainderSort (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  antitonePermutation (remainderKey v σ)

def coarsePermutation (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  (remainderSort v σ).trans σ

@[simp] theorem coarsePermutation_apply (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d))
    (a : Fin d) : coarsePermutation v σ a = σ (remainderSort v σ a) := rfl

@[simp] theorem coarsePermutation_symm_apply (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d))
    (a : Fin d) : (coarsePermutation v σ).symm a = (remainderSort v σ).symm (σ.symm a) := rfl

theorem remainder_antitone (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d)) :
    Antitone (fun a => (v (coarsePermutation v σ a)).val % m) :=
  antitone_comp_antitonePermutation (remainderKey v σ)

/-- Stable sorting of the remainders retains the fine-prefix order
inside each equal-remainder block. -/
theorem equal_remainder_rank (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d))
    {a b : Fin d} (hab : a ≤ b)
    (he : (v (coarsePermutation v σ a)).val % m =
      (v (coarsePermutation v σ b)).val % m) :
    σ.symm (coarsePermutation v σ a) ≤ σ.symm (coarsePermutation v σ b) := by
  rcases lt_or_eq_of_le hab with hab | rfl
  · have hs := antitonePermutation_tie (remainderKey v σ) a b hab he
    simpa only [coarsePermutation_apply, Equiv.symm_apply_apply, remainderSort] using hs.le
  · exact le_rfl

theorem local_coarse_vertex (hn : 0 < n) (hm : 0 < m)
    (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d))
    (k : Fin (d+1)) (j : Fin d) :
    localGridCoordinates (coarseBase hm v)
      (gridCellBasis (n*m) (Nat.mul_pos hn hm) v σ k) j =
        (((v j).val % m : ℕ) + chainVertex σ k j : ℝ) / m := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdec : (v j : ℝ) = (m : ℝ) * ((v j).val / m : ℕ) + ((v j).val % m : ℕ) := by
    exact_mod_cast (Nat.div_add_mod (v j).val m).symm
  simp only [localGridCoordinates, gridCellBasis_apply_coord, coarseBase, Nat.cast_mul]
  rw [hdec]
  field_simp [hnR, hmR]
  ring

/-- Every actual fine chain vertex lies in the constructed coarse
simplex, including cube boundaries and tied remainders. -/
theorem fine_vertex_mem_coarse (hn : 0 < n) (hm : 0 < m)
    (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d)) (k : Fin (d+1)) :
    gridCellBasis (n*m) (Nat.mul_pos hn hm) v σ k ∈
      convexHull ℝ (range (gridCellBasis n hn (coarseBase hm v) (coarsePermutation v σ))) := by
  apply (mem_gridCell_iff_localOrdered n hn _ _ _).mpr
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  constructor
  · intro j
    rw [local_coarse_vertex hn hm]
    have hr : (((v j).val % m : ℕ) : ℝ) + 1 ≤ m := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt (v j).val hm)
    have hc := (chainVertex_mem_orderedUnitSimplex σ k).1 j
    constructor
    · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hc.1) hmR.le
    · apply (div_le_one hmR).mpr
      linarith
  · intro a b hab
    change localGridCoordinates (coarseBase hm v)
        (gridCellBasis (n*m) (Nat.mul_pos hn hm) v σ k) (coarsePermutation v σ b) ≤
      localGridCoordinates (coarseBase hm v)
        (gridCellBasis (n*m) (Nat.mul_pos hn hm) v σ k) (coarsePermutation v σ a)
    rw [local_coarse_vertex hn hm, local_coarse_vertex hn hm]
    apply (div_le_div_iff_of_pos_right hmR).mpr
    have hr := remainder_antitone v σ hab
    by_cases he : (v (coarsePermutation v σ a)).val % m =
        (v (coarsePermutation v σ b)).val % m
    · have hc := chainVertex_le_of_rank_le σ k (equal_remainder_rank v σ hab he)
      rw [he]
      exact add_le_add le_rfl hc
    · have hstep : (v (coarsePermutation v σ b)).val % m + 1 ≤
          (v (coarsePermutation v σ a)).val % m := Nat.succ_le_of_lt (lt_of_le_of_ne hr (Ne.symm he))
      have hstepR : (((v (coarsePermutation v σ b)).val % m : ℕ) : ℝ) + 1 ≤
          ((v (coarsePermutation v σ a)).val % m : ℕ) := by exact_mod_cast hstep
      have ha := (chainVertex_mem_orderedUnitSimplex σ k).1 (coarsePermutation v σ a)
      have hb := (chainVertex_mem_orderedUnitSimplex σ k).1 (coarsePermutation v σ b)
      linarith

theorem fine_cell_subset_coarse (hn : 0 < n) (hm : 0 < m)
    (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d)) :
    convexHull ℝ (range (gridCellBasis (n*m) (Nat.mul_pos hn hm) v σ)) ⊆
      convexHull ℝ (range (gridCellBasis n hn (coarseBase hm v) (coarsePermutation v σ))) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨k, rfl⟩
  exact fine_vertex_mem_coarse hn hm v σ k

/-- A strict key inequality controls the inverse order without any
condition on the original coordinate labels. -/
theorem coarse_rank_of_remainder_lt (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d))
    {i j : Fin d} (hkey : (v j).val % m < (v i).val % m) :
    (coarsePermutation v σ).symm i ≤ (coarsePermutation v σ).symm j := by
  change (remainderSort v σ).symm (σ.symm i) ≤ (remainderSort v σ).symm (σ.symm j)
  by_contra hnot
  have hr := lt_of_not_ge hnot
  have hmono := antitone_comp_antitonePermutation (remainderKey v σ) hr.le
  have he : (v i).val % m ≤ (v j).val % m := by
    simpa only [remainderKey, remainderSort, Function.comp_def, Equiv.apply_symm_apply] using hmono
  exact (not_lt_of_ge he) hkey

theorem coarse_rank_of_remainder_eq (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d))
    {i j : Fin d} (hkey : (v i).val % m = (v j).val % m)
    (hrank : σ.symm i ≤ σ.symm j) :
    (coarsePermutation v σ).symm i ≤ (coarsePermutation v σ).symm j := by
  apply antitonePermutation_symm_le_of_key_le (remainderKey v σ) hrank
  simpa only [remainderKey, Equiv.apply_symm_apply] using hkey.ge

/-- The actual parent remains in the ordered reference simplex.
An equal coarse-base pair is ordered by the remainder, then by the
original admissible fine permutation. -/
theorem coarse_admissible (hn : 0 < n) (hm : 0 < m)
    (v : Fin d → Fin (n*m)) (σ : Equiv.Perm (Fin d))
    (hadm : orderedCellAdmissible (n*m) (Nat.mul_pos hn hm) v σ) :
    orderedCellAdmissible n hn (coarseBase hm v) (coarsePermutation v σ) := by
  have hbase := orderedCellAdmissible_base_antitone (n*m) (Nat.mul_pos hn hm) v σ hadm
  apply (orderedCellAdmissible_iff_base_rank_order n hn _ _).mpr
  constructor
  · intro i j hij
    exact Nat.div_le_div_right (hbase hij)
  · intro i j hij heq
    have hquot : (v i).val / m = (v j).val / m := congrArg Fin.val heq
    have hi := Nat.div_add_mod (v i).val m
    have hj := Nat.div_add_mod (v j).val m
    have hv : (v j).val ≤ (v i).val := hbase hij
    have hrem : (v j).val % m ≤ (v i).val % m := by
      rw [hquot] at hi
      omega
    rcases lt_or_eq_of_le hrem with hlt | he
    · exact coarse_rank_of_remainder_lt v σ hlt
    · have hvEq : v i = v j := by
        apply Fin.ext
        rw [hquot] at hi
        omega
      exact coarse_rank_of_remainder_eq v σ he.symm
        (orderedCellAdmissible_equal_base_rank_order (n*m) (Nat.mul_pos hn hm) v σ hadm hij hvEq)

def coarseLabel (hn : 0 < n) (hm : 0 < m)
    (q : OrderedGridCellLabel d (n*m) (Nat.mul_pos hn hm)) : OrderedGridCellLabel d n hn :=
  ⟨(coarseBase hm q.val.1, coarsePermutation q.val.1 q.val.2),
    coarse_admissible hn hm q.val.1 q.val.2 q.property⟩

theorem macro_fine_subset_coarse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : AffineBasis (Fin (d+1)) ℝ E) (hn : 0 < n) (hm : 0 < m)
    (q : OrderedGridCellLabel d (n*m) (Nat.mul_pos hn hm)) :
    convexHull ℝ (range (macroGridBases b (n*m) (Nat.mul_pos hn hm) q)) ⊆
      convexHull ℝ (range (macroGridBases b n hn (coarseLabel hn hm q))) := by
  change convexHull ℝ (range (macroGridCellBasis b (n*m) (Nat.mul_pos hn hm) q.val.1 q.val.2)) ⊆
    convexHull ℝ (range (macroGridCellBasis b n hn (coarseBase hm q.val.1)
      (coarsePermutation q.val.1 q.val.2)))
  rw [macroGridCellBasis_carrier, macroGridCellBasis_carrier]
  exact Set.image_mono (fine_cell_subset_coarse hn hm q.val.1 q.val.2)

end RitzPk.Completion.Geometry.OrderedGridParents
