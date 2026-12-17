import Mathlib.Analysis.Real.Pi.Bounds
import RitzPk.ObstacleSeries

/-! Uniform bounds and extrema in arbitrary intervals, with explicit constants. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

def low (n : ℕ) (x : ℝ) := ∑ m ∈ Finset.range (n+1), wave m x

theorem low_lip (n : ℕ) (x y : ℝ) :
    |low n x - low n y| ≤ lam n * |x-y| := by
  unfold low
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hs := ((a_sum 0).sum_le_tsum (Finset.range (n+1))
    (fun _ _ => (a_pos _).le)).trans a_total
  have hl := lam_pos n
  calc
    _ ≤ ∑ m ∈ Finset.range (n+1), a m * (8 * lam n * |x-y|) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [wave,wave,←mul_sub,abs_mul,abs_of_pos (a_pos m)]
      apply mul_le_mul_of_nonneg_left _ (a_pos _).le
      apply (Real.abs_sin_sub_sin_le _ _).trans
      rw [←mul_sub,abs_mul,abs_of_pos (by have := lam_pos m; positivity)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith [Real.pi_lt_four])
          (lam_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hm))) (lam_pos m).le
          (by norm_num)) (abs_nonneg _)
    _ ≤ 1/8 * (8 * lam n * |x-y|) := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

theorem low_err (n : ℕ) (x : ℝ) : |g x - low n x| ≤ 2*a (n+1) := by
  have hs : Summable fun m => wave m x := wave_sum 0 x
  rw [g, ←hs.sum_add_tsum_nat_add (n+1),low,add_sub_cancel_left]
  exact tail_bound _ _

theorem diff_upper (n : ℕ) (x y : ℝ) :
    |g x - g y| ≤ lam n * |x-y| + 4*a (n+1) := by
  have hx := abs_le.mp (low_err n x)
  have hy := abs_le.mp (low_err n y)
  have hz := abs_le.mp (low_lip n x y)
  rw [abs_le]
  constructor <;> linarith

theorem lam_ratio (n : ℕ) :
    lam n / lam (n+1) ≤ a (n+1) / 4 := by
  have h₁ : (A (n+1):ℝ) = R n ^ 2 := by exact_mod_cast A_step n
  have h₂ : (R (n+1):ℝ) = A (n+1) ^ 2 := by simp [R]
  have hr : (16:ℝ) ≤ R n := by exact_mod_cast R_min n
  have h₃ : (R n:ℝ)+2 ≤ A (n+1) := by nlinarith
  unfold lam a
  rw [←Real.rpow_sub (by norm_num)]
  calc
    _ ≤ (2:ℝ)^(-(A (n+1):ℝ)-(2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    _ = _ := by rw [Real.rpow_sub (by norm_num)]; norm_num

theorem extrema (n : ℕ) (L U : ℝ) (h : 4 / lam n ≤ U - L) :
    ∃ x ∈ Icc L U, ∃ y ∈ Icc L U, y-x = 1/(2*lam n) ∧
      wave n x = a n ∧ wave n y = -a n := by
  let k := ⌈L * lam n⌉
  have hl := lam_pos n
  have h₁ : L * lam n ≤ k := Int.le_ceil _
  have h₂ : (k:ℝ) < L * lam n + 1 := Int.ceil_lt_add_one _
  rw [div_le_iff₀ hl] at h
  refine ⟨((k:ℝ)+1/4)/lam n,⟨(le_div_iff₀ hl).mpr (by linarith),
    (div_le_iff₀ hl).mpr (by linarith)⟩, ((k:ℝ)+3/4)/lam n,
    ⟨(le_div_iff₀ hl).mpr (by linarith), (div_le_iff₀ hl).mpr (by linarith)⟩,
    by field_simp; ring, ?_, ?_⟩
  · rw [wave,show 2*Real.pi*lam n*(((k:ℝ)+1/4)/lam n) =
      Real.pi/2 + k*(2*Real.pi) by field_simp; ring,
      Real.sin_add_int_mul_two_pi,Real.sin_pi_div_two,mul_one]
  · rw [wave,show 2*Real.pi*lam n*(((k:ℝ)+3/4)/lam n) =
      (Real.pi/2 + Real.pi) + k*(2*Real.pi) by field_simp; ring,
      Real.sin_add_int_mul_two_pi,Real.sin_add_pi,Real.sin_pi_div_two,mul_neg,mul_one]

theorem oscillation (n : ℕ) (L U : ℝ) (h : 4 / lam (n+1) ≤ U - L) :
    ∃ x ∈ Icc L U, ∃ y ∈ Icc L U, |x-y| = 1/(2*lam (n+1)) ∧
      a (n+1) ≤ g x - g y := by
  obtain ⟨x,hx,y,hy,e,ex,ey⟩ := extrema _ _ _ h
  have hl := lam_pos (n+1)
  have hab : |x-y| = 1/(2*lam (n+1)) := by
    rw [abs_sub_comm,e,abs_of_pos (by positivity)]
  refine ⟨x,hx,y,hy,hab,?_⟩
  have hz := (abs_le.mp (low_lip n x y)).1
  rw [hab,show lam n * (1 / (2 * lam (n+1))) = lam n / lam (n+1)/2 by ring] at hz
  have h₁ := (abs_le.mp (low_err (n+1) x)).1
  have h₂ := (abs_le.mp (low_err (n+1) y)).2
  have low_eq (t : ℝ) : low (n+1) t = low n t + wave (n+1) t :=
    Finset.sum_range_succ _ _
  rw [low_eq,ex] at h₁
  rw [low_eq,ey] at h₂
  linarith [lam_ratio n, a_gap (n+1), a_pos (n+1)]

end RitzPk.Obstacle.Sparse
