import RitzMain.Geometry.OrderedGridCoverage

/-!
An exact discrete criterion for the actual ordered grid-cell admissibility.

The integer base is antitone. Within each equal-base block, the permutation
visits coordinates in the natural order. No restriction on the permutation
across different bases is needed: the integer gap absorbs the zero-one chain
increments. This includes dimension zero and every positive resolution.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

theorem chainVertex_le_of_rank_le {d : ℕ} (σ : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) {i j : Fin d} (h : σ.symm i ≤ σ.symm j) :
    chainVertex σ k j ≤ chainVertex σ k i := by
  by_cases hj : (σ.symm j).val < k.val
  · have hi : (σ.symm i).val < k.val := lt_of_le_of_lt h hj
    simp [chainVertex, hi, hj]
  · simp only [chainVertex, if_neg hj]
    split_ifs <;> norm_num

/-- The full family of chain prefixes detects the exact coordinate-rank order. -/
theorem chainVertex_le_all_iff_rank_le {d : ℕ} (σ : Equiv.Perm (Fin d))
    (i j : Fin d) :
    (∀ k : Fin (d + 1), chainVertex σ k j ≤ chainVertex σ k i) ↔
      σ.symm i ≤ σ.symm j := by
  constructor
  · intro h
    by_contra hr
    have hji : (σ.symm j).val < (σ.symm i).val := lt_of_not_ge hr
    have hi : ¬(σ.symm i).val < (σ.symm j).succ.val := by
      simp only [Fin.val_succ]
      omega
    have hj : (σ.symm j).val < (σ.symm j).succ.val := by
      simp only [Fin.val_succ]
      omega
    have hs := h (σ.symm j).succ
    simp only [chainVertex, if_neg hi, if_pos hj] at hs
    norm_num at hs
  · intro h k
    exact chainVertex_le_of_rank_le σ k h

theorem orderedCellAdmissible_base_antitone {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
    (hadm : orderedCellAdmissible n hn v σ) : Antitone v := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  intro i j hij
  have hg : gridCellBasis n hn v σ 0 j ≤ gridCellBasis n hn v σ 0 i := by
    simpa only [Function.comp_def, Equiv.refl_apply] using (hadm 0).2 hij
  rw [gridCellBasis_apply_coord, gridCellBasis_apply_coord] at hg
  simp only [chainVertex_zero, Pi.zero_apply, add_zero] at hg
  have hv := (div_le_div_iff_of_pos_right hnR).mp hg
  exact_mod_cast hv

theorem orderedCellAdmissible_equal_base_rank_order {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
    (hadm : orderedCellAdmissible n hn v σ)
    {i j : Fin d} (hij : i ≤ j) (heq : v i = v j) :
    σ.symm i ≤ σ.symm j := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hr
  have hji : (σ.symm j).val < (σ.symm i).val := lt_of_not_ge hr
  have hi : ¬(σ.symm i).val < (σ.symm j).succ.val := by
    simp only [Fin.val_succ]
    omega
  have hj : (σ.symm j).val < (σ.symm j).succ.val := by
    simp only [Fin.val_succ]
    omega
  have hg : gridCellBasis n hn v σ (σ.symm j).succ j ≤
      gridCellBasis n hn v σ (σ.symm j).succ i := by
    simpa only [Function.comp_def, Equiv.refl_apply] using
      (hadm (σ.symm j).succ).2 hij
  rw [gridCellBasis_apply_coord, gridCellBasis_apply_coord] at hg
  have hv := (div_le_div_iff_of_pos_right hnR).mp hg
  rw [heq] at hv
  simp only [chainVertex, if_pos hj, if_neg hi, add_zero] at hv
  linarith

/-- The admissibility predicate is equivalent to explicit integer-base and
equal-base rank conditions; neither direction assumes a containing cell oracle. -/
theorem orderedCellAdmissible_iff_base_rank_order {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    orderedCellAdmissible n hn v σ ↔
      Antitone v ∧ ∀ i j : Fin d, i ≤ j → v i = v j → σ.symm i ≤ σ.symm j := by
  constructor
  · intro h
    exact ⟨orderedCellAdmissible_base_antitone n hn v σ h,
      fun _ _ hij heq => orderedCellAdmissible_equal_base_rank_order n hn v σ h hij heq⟩
  · rintro ⟨hbase, hrank⟩ k
    refine ⟨gridCellBasis_mem_unitCube n hn v σ k, ?_⟩
    intro i j hij
    change gridCellBasis n hn v σ k j ≤ gridCellBasis n hn v σ k i
    rw [gridCellBasis_apply_coord, gridCellBasis_apply_coord]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_le_div_iff_of_pos_right hnR).2
    by_cases heq : v i = v j
    · have hc := chainVertex_le_of_rank_le σ k (hrank i j hij heq)
      rw [heq]
      exact add_le_add le_rfl hc
    · have hb : (v j).val ≤ (v i).val := hbase hij
      have hne : (v j).val ≠ (v i).val := by
        intro h
        exact heq (Fin.ext h.symm)
      have hstep : (v j).val + 1 ≤ (v i).val := by omega
      have hstepR : (v j : ℝ) + 1 ≤ (v i : ℝ) := by exact_mod_cast hstep
      have hj := (chainVertex_mem_orderedUnitSimplex σ k).1 j
      have hi := (chainVertex_mem_orderedUnitSimplex σ k).1 i
      linarith

end
end RitzMain.Geometry.OrderedRefinement
