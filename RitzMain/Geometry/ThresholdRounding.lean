import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
Threshold rounding respects the endpoint identification of adjacent unit cells.

Two representations of one real coordinate by a natural base and a fractional
part in the closed unit interval differ only by the identification of 1 with
the next cell's 0. Every threshold in [0, 1) respects that identification.
No geometric-position or conformity assumption is used.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

def thresholdIndicator (a t : ℝ) : ℝ := if a < t then 1 else 0

@[simp] theorem thresholdIndicator_zero {a : ℝ} (ha : 0 ≤ a) :
    thresholdIndicator a 0 = 0 := by
  simp [thresholdIndicator, not_lt_of_ge ha]

@[simp] theorem thresholdIndicator_one {a : ℝ} (ha : a < 1) :
    thresholdIndicator a 1 = 1 := by
  simp [thresholdIndicator, ha]

theorem thresholdIndicator_bounds (a t : ℝ) :
    0 ≤ thresholdIndicator a t ∧ thresholdIndicator a t ≤ 1 := by
  unfold thresholdIndicator
  split_ifs <;> norm_num

/-- Threshold rounding is independent of the choice of closed unit-cell
representation of the same physical coordinate, including shared endpoints. -/
theorem base_add_thresholdIndicator_eq {u v : ℕ} {x y a : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (heq : (u : ℝ) + x = (v : ℝ) + y) (ha : 0 ≤ a ∧ a < 1) :
    (u : ℝ) + thresholdIndicator a x = (v : ℝ) + thresholdIndicator a y := by
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hgap : (u : ℝ) + 1 ≤ (v : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt huv
    have hxy : x = 1 ∧ y = 0 := by constructor <;> linarith
    rcases hxy with ⟨rfl, rfl⟩
    rw [thresholdIndicator_one ha.2, thresholdIndicator_zero ha.1]
    linarith
  · have hxy : x = y := by linarith
    rw [hxy]
  · have hgap : (v : ℝ) + 1 ≤ (u : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hvu
    have hxy : x = 0 ∧ y = 1 := by constructor <;> linarith
    rcases hxy with ⟨rfl, rfl⟩
    rw [thresholdIndicator_zero ha.1, thresholdIndicator_one ha.2]
    linarith

end
end RitzMain.Geometry.OrderedRefinement
