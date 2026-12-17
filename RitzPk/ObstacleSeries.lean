import RitzPk.ObstacleFacet
import RitzPk.Completion.Core.FavorableScales

noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

def A (n : ℕ) : ℕ := 2^(2*4^n)
def R (n : ℕ) := A n ^ 2
def a (n : ℕ) := (2:ℝ)^(-(A n:ℝ))
def lam (n : ℕ) := (2:ℝ)^(R n:ℝ)
def wave (n : ℕ) (x : ℝ) := a n * Real.sin (2 * Real.pi * lam n * x)
def g (x : ℝ) := ∑' n, wave n x

theorem R_eq (n : ℕ) : R n = 2^4^(n+1) := by
  unfold R A
  rw [←pow_mul,pow_succ 4]
  congr 1
  ring

theorem A_step (n : ℕ) : A (n+1) = R n ^ 2 := by
  rw [R_eq]
  unfold A
  rw [←pow_mul,mul_comm]

theorem A_min (n : ℕ) : 4 ≤ A n := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ 2*4^n from Nat.mul_le_mul_left 2 (show 0 < 4^n by positivity))

theorem R_min (n : ℕ) : 16 ≤ R n := Nat.pow_le_pow_left (A_min n) 2

theorem A_R (n : ℕ) : A n ≤ R n := by
  unfold R
  nlinarith [A_min n]

theorem A_gap (n : ℕ) : A n + 4 ≤ A (n+1) := by
  rw [A_step]
  nlinarith [A_R n, R_min n]

theorem A_strict : StrictMono A :=
  strictMono_nat_of_lt_succ fun n => by have := A_gap n; omega

theorem lam_mono : Monotone lam := by
  intro m n h
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Nat.cast_le.mpr (Nat.pow_le_pow_left (A_strict.monotone h) 2))

theorem a_pos (n : ℕ) : 0 < a n := Real.rpow_pos_of_pos (by norm_num) _
theorem lam_pos (n : ℕ) : 0 < lam n := Real.rpow_pos_of_pos (by norm_num) _

theorem a_gap (n : ℕ) : a (n+1) ≤ a n / 16 := by
  have h : (A n:ℝ) + 4 ≤ A (n+1) := by exact_mod_cast A_gap n
  unfold a
  calc
    _ ≤ (2:ℝ)^(-(A n:ℝ)-(4:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_sub (by norm_num)]; norm_num

theorem a_geometric (m n : ℕ) : a (m+n) ≤ a n * (1/2:ℝ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, pow_succ]
    linarith [a_gap (m+n), a_pos (m+n)]

theorem geo_sum (n : ℕ) : Summable fun m : ℕ => a n * (1/2:ℝ)^m :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _

theorem a_sum (n : ℕ) : Summable fun m => a (m+n) :=
  Summable.of_nonneg_of_le (fun _ => (a_pos _).le) (fun m => a_geometric m n) (geo_sum n)

theorem a_tail (n : ℕ) : ∑' m, a (m+n) ≤ 2*a n := by
  apply ((a_sum n).tsum_le_tsum (fun m => a_geometric m n) (geo_sum n)).trans
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (by ring)

theorem a_total : ∑' m, a m ≤ 1/8 := by
  have h := a_tail 0
  have hv : a 0 = 1/16 := by norm_num [a,A,Real.rpow_neg]
  simp only [hv, Nat.add_zero] at h
  linarith

theorem wave_bound (n : ℕ) (x : ℝ) : ‖wave n x‖ ≤ a n := by
  rw [Real.norm_eq_abs,wave,abs_mul,abs_of_pos (a_pos n)]
  exact mul_le_of_le_one_right (a_pos _).le (Real.abs_sin_le_one _)

theorem wave_sum (n : ℕ) (x : ℝ) : Summable fun m => wave (m+n) x :=
  (a_sum n).of_norm_bounded fun _ => wave_bound _ _

theorem continuous_g : Continuous g :=
  continuous_tsum (fun n => by unfold wave; fun_prop) (a_sum 0) wave_bound

theorem tail_bound (n : ℕ) (x : ℝ) : |∑' m, wave (m+n) x| ≤ 2*a n := by
  rw [←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ((wave_sum n x).norm)).trans
    (((wave_sum n x).norm.tsum_le_tsum (fun _ => wave_bound _ _) (a_sum n)).trans (a_tail n))

theorem g_bound (x : ℝ) : |g x| ≤ 1/8 := by
  rw [←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ((wave_sum 0 x).norm)).trans
    (((wave_sum 0 x).norm.tsum_le_tsum (fun _ => wave_bound _ _) (a_sum 0)).trans a_total)

end RitzPk.Obstacle.Sparse
