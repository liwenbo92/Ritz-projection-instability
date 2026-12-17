import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
Actual telescoping weights for ordered cube-grid chain simplices. The endpoint
sequence is 1, x(σ0), ..., x(σ(d-1)), 0, including the empty-coordinate case.
These weights are constructed, not supplied convex-combination witnesses.
No reference covering, conformity or regular C2 triangulation is assumed here.
-/

set_option autoImplicit false
open Finset
open scoped BigOperators

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

theorem sum_Ico_reverse_differences (y : ℕ → ℝ) {a n : ℕ} (ha : a ≤ n) :
    ∑ k ∈ Ico a n, (y k - y (k + 1)) = y a - y n := by
  rw [Finset.sum_Ico_eq_sub _ ha, Finset.sum_range_sub', Finset.sum_range_sub']
  ring

theorem sum_fin_tail_differences (y : ℕ → ℝ) {a n : ℕ} (ha : a ≤ n) :
    ∑ k : Fin n, (if a ≤ k.val then y k.val - y (k.val + 1) else 0) = y a - y n := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => if a ≤ k then y k - y (k + 1) else 0) n]
  rw [← Finset.sum_filter]
  have hset : (range n).filter (fun k => a ≤ k) = Ico a n := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hset]
  exact sum_Ico_reverse_differences y ha

def extendedCoordinate {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if hk : k - 1 < d then x (σ ⟨k - 1, hk⟩) else 0

@[simp] theorem extendedCoordinate_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    extendedCoordinate σ x 0 = 1 := by simp [extendedCoordinate]

@[simp] theorem extendedCoordinate_last {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    extendedCoordinate σ x (d + 1) = 0 := by simp [extendedCoordinate]

@[simp] theorem extendedCoordinate_succ {d : ℕ} (σ : Equiv.Perm (Fin d))
    (x : Fin d → ℝ) (j : Fin d) : extendedCoordinate σ x (j.val + 1) = x (σ j) := by
  simp [extendedCoordinate, j.isLt]

theorem extendedCoordinate_bounds {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ)
    (hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (k : ℕ) :
    0 ≤ extendedCoordinate σ x k ∧ extendedCoordinate σ x k ≤ 1 := by
  unfold extendedCoordinate
  split_ifs with hk hkd
  · norm_num
  · exact hbox _
  · norm_num

theorem extendedCoordinate_antitone {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ)
    (hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (hmono : Antitone (x ∘ σ)) :
    Antitone (extendedCoordinate σ x) := by
  intro k l hkl
  by_cases hk : k = 0
  · subst k
    simpa only [extendedCoordinate_zero] using (extendedCoordinate_bounds σ x hbox l).2
  have hl : l ≠ 0 := by omega
  by_cases hld : l - 1 < d
  · have hkd : k - 1 < d := by omega
    simp only [extendedCoordinate, if_neg hk, if_neg hl, dif_pos hkd, dif_pos hld]
    apply hmono
    change l - 1 ≥ k - 1
    omega
  · simp only [extendedCoordinate, if_neg hl, dif_neg hld]
    exact (extendedCoordinate_bounds σ x hbox k).1

def coordinateWeight {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ)
    (k : Fin (d + 1)) : ℝ := extendedCoordinate σ x k.val - extendedCoordinate σ x (k.val + 1)

theorem coordinateWeight_sum {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    ∑ k, coordinateWeight σ x k = 1 := by
  unfold coordinateWeight
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => extendedCoordinate σ x k - extendedCoordinate σ x (k + 1)) (d + 1),
    Finset.sum_range_sub']
  simp

theorem coordinateWeight_nonneg {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ)
    (hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (hmono : Antitone (x ∘ σ)) (k : Fin (d + 1)) :
    0 ≤ coordinateWeight σ x k := by
  exact sub_nonneg.mpr (extendedCoordinate_antitone σ x hbox hmono (Nat.le_succ k.val))

theorem coordinateWeight_tail {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ)
    (j : Fin d) :
    ∑ k : Fin (d + 1), (if j.val < k.val then coordinateWeight σ x k else 0) = x (σ j) := by
  have h := sum_fin_tail_differences (extendedCoordinate σ x)
    (a := j.val + 1) (n := d + 1) (by omega)
  have hiff : ∀ k : Fin (d + 1), (j.val + 1 ≤ k.val) = (j.val < k.val) := by
    intro k
    exact propext (by omega)
  simpa only [hiff, coordinateWeight, extendedCoordinate_succ, extendedCoordinate_last,
    sub_zero] using h

end
end RitzMain.Geometry.OrderedRefinement
