import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace RitzPk.CornerV5

/-- Coefficients of the two-node Dirichlet quadratic form. -/
structure Form where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Form
variable (q : Form) (r z : ℝ)
def Q (x y : ℝ) := q.a*x^2 + 2*q.b*x*y + q.c*y^2
def step (w : ℝ) := -q.b / (q.c+r*w)
def Z : ℕ → ℝ
  | 0 => z
  | n+1 => q.a + q.b*q.step r (Z n)

def chain : ℕ → (ℕ → ℝ) → ℝ
  | 0, v => z*(v 0)^2
  | n+1, v => q.Q (v 0) (v 1) + r*chain n (fun i => v (i+1))

theorem complete_square (n : ℕ) (h : 0 < q.c+r*q.Z r z n) (x y : ℝ) :
    q.Q x y + r*q.Z r z n*y^2 =
    q.Z r z (n+1)*x^2 + (q.c+r*q.Z r z n)*(y-q.step r (q.Z r z n)*x)^2 := by
  rw [Z]
  unfold Q step
  field_simp
  ring

variable {q r z} {p C : ℝ}

theorem bounds (hr : 0 < r) (hr' : 4*r < 1) (hz : 0 ≤ z)
    (hp : 0 < p) (hl : ∀ x y, p*(2*x+y)^2 ≤ q.Q x y) (ht : q.Q 1 (-2) ≤ C)
    (n : ℕ) :
    0 ≤ q.Z r z n ∧ q.Z r z n ≤ max z (C/(1-4*r)) := by
  have hc : p ≤ q.c := by simpa [Q] using hl 0 1
  induction n with
  | zero => exact ⟨hz,le_max_left _ _⟩
  | succ n ih =>
    have h := add_pos_of_pos_of_nonneg (hp.trans_le hc) (mul_nonneg hr.le ih.1)
    let t := q.step r (q.Z r z n)
    have he := q.complete_square r z n h 1 t
    simp only [← show t = q.step r (q.Z r z n) from rfl,one_pow,mul_one,sub_self,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at he
    constructor
    · rw [← he]
      exact add_nonneg ((mul_nonneg hp.le (sq_nonneg _)).trans (hl _ _))
        (mul_nonneg (mul_nonneg hr.le ih.1) (sq_nonneg _))
    · let M := max z (C/(1-4*r))
      have hm : C ≤ M*(1-4*r) :=
        (div_le_iff₀ (by linarith : 0 < 1-4*r)).mp (le_max_right _ _)
      have hb := q.complete_square r z n h 1 (-2)
      have hs := mul_nonneg h.le (sq_nonneg (-2-q.step r (q.Z r z n)*1))
      unfold M at hm
      linarith [mul_le_mul_of_nonneg_left ih.2 hr.le]

theorem step_large (hr : 0 < r) (hr' : 4*r < 1) (hz : 0 ≤ z)
    (hp : 0 < p) (hl : ∀ x y, p*(2*x+y)^2 ≤ q.Q x y) (ht : q.Q 1 (-2) ≤ C)
    (hs : 4*max z (C/(1-4*r)) ≤ p) (n : ℕ) :
    |2+q.step r (q.Z r z n)| ≤ 1/2 ∧ 3/2 ≤ |q.step r (q.Z r z n)| := by
  have h₁ := (bounds hr hr' hz hp hl ht n).1
  have h₂ := (bounds hr hr' hz hp hl ht (n+1)).2
  have hc : p ≤ q.c := by simpa [Q] using hl 0 1
  have h := add_pos_of_pos_of_nonneg (hp.trans_le hc) (mul_nonneg hr.le h₁)
  let t := q.step r (q.Z r z n)
  have he := q.complete_square r z n h 1 t
  have hzero : t-q.step r (q.Z r z n)*1 = 0 := by simp [t]
  rw [hzero] at he
  have ht' : (2+t)^2 ≤ (1/2:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith [hl 1 t,mul_nonneg (mul_nonneg hr.le h₁) (sq_nonneg t)]
  have hab : |2+t| ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rwa [sq_abs]
  exact ⟨hab,by change 3/2 ≤ |t|;linarith [(abs_le.mp hab).2,neg_le_abs t]⟩
end Form

end RitzPk.CornerV5
