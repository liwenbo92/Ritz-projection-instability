import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
Actual bounded grid indices and fractional coordinates on the closed unit cube.
Clamping the floor at n-1 assigns the endpoint1 to the final cell with fractional
coordinate1. No generic-position exclusion or missing boundary points occurs.
The construction works for every positive natural grid resolution.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

def gridBase (n : ℕ) (t : ℝ) : ℕ := min ⌊(n : ℝ) * t⌋₊ (n - 1)

def gridFraction (n : ℕ) (t : ℝ) : ℝ := (n : ℝ) * t - (gridBase n t : ℝ)

theorem gridBase_lt (n : ℕ) (hn : 0 < n) (t : ℝ) : gridBase n t < n := by
  have h := min_le_right ⌊(n : ℝ) * t⌋₊ (n - 1)
  change min ⌊(n : ℝ) * t⌋₊ (n - 1) < n
  omega

theorem gridBase_mono (n : ℕ) : Monotone (gridBase n) := by
  intro a b hab
  exact min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n)))

theorem gridFraction_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gridFraction n t := by
  have hfloor := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht)
  have hmin : (gridBase n t : ℝ) ≤ (⌊(n : ℝ) * t⌋₊ : ℝ) := by
    exact_mod_cast (min_le_left ⌊(n : ℝ) * t⌋₊ (n - 1))
  exact sub_nonneg.mpr (hmin.trans hfloor)

theorem gridFraction_le_one (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : t ≤ 1) :
    gridFraction n t ≤ 1 := by
  by_cases hf : ⌊(n : ℝ) * t⌋₊ ≤ n - 1
  · have h := Nat.lt_floor_add_one ((n : ℝ) * t)
    change (n : ℝ) * t - (min ⌊(n : ℝ) * t⌋₊ (n - 1) : ℕ) ≤ 1
    rw [min_eq_left hf]
    linarith
  · have hmin : min ⌊(n : ℝ) * t⌋₊ (n - 1) = n - 1 := min_eq_right (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    have hnt : (n : ℝ) * t ≤ n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    change (n : ℝ) * t - (min ⌊(n : ℝ) * t⌋₊ (n - 1) : ℕ) ≤ 1
    rw [hmin, hcast]
    linarith

theorem gridFraction_bounds (n : ℕ) (hn : 0 < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ gridFraction n t ∧ gridFraction n t ≤ 1 :=
  ⟨gridFraction_nonneg n ht0, gridFraction_le_one n hn ht1⟩

theorem grid_scalar_reconstruction (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (gridBase n t : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ * gridFraction n t = t := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold gridFraction
  field_simp [hne]
  <;> ring

@[simp] theorem gridBase_zero (n : ℕ) : gridBase n 0 = 0 := by simp [gridBase]

@[simp] theorem gridBase_one (n : ℕ) : gridBase n 1 = n - 1 := by simp [gridBase]

@[simp] theorem gridFraction_zero (n : ℕ) : gridFraction n 0 = 0 := by simp [gridFraction]

theorem gridFraction_one (n : ℕ) (hn : 0 < n) : gridFraction n 1 = 1 := by
  simp only [gridFraction, gridBase_one, mul_one]
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  norm_num

def gridIndex {d : ℕ} (n : ℕ) (hn : 0 < n) (x : Fin d → ℝ) : Fin d → Fin n :=
  fun j => ⟨gridBase n (x j), gridBase_lt n hn (x j)⟩

def gridOrigin {d n : ℕ} (v : Fin d → Fin n) : Fin d → ℝ :=
  fun j => (v j : ℝ) / (n : ℝ)

def gridFractionVector {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => gridFraction n (x j)

theorem gridFractionVector_bounds {d : ℕ} (n : ℕ) (hn : 0 < n) (x : Fin d → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∀ j, 0 ≤ gridFractionVector n x j ∧ gridFractionVector n x j ≤ 1 := by
  intro j
  exact gridFraction_bounds n hn (hx j).1 (hx j).2

theorem grid_vector_reconstruction {d : ℕ} (n : ℕ) (hn : 0 < n) (x : Fin d → ℝ) :
    gridOrigin (gridIndex n hn x) + (n : ℝ)⁻¹ • gridFractionVector n x = x := by
  ext j
  exact grid_scalar_reconstruction n hn (x j)

end
end RitzMain.Geometry.OrderedRefinement
