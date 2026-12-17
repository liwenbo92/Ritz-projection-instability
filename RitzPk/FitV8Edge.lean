import RitzPk.FitV8Frame
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge
open Polynomial Set Filter
open scoped Topology BigOperators
variable {q : ℕ} {a h x : ℝ}

def node (a h : ℝ) (i : ℕ) := a + i*h
def poly (q : ℕ) (a h : ℝ) : ℝ[X] :=
  X^(q+1) - ∏ i ∈ Finset.range (q+1), (X - C (node a h i))

theorem degree_le (q : ℕ) (a h : ℝ) : (poly q a h).natDegree ≤ q := by
  have hm (m : ℕ) : IsMonicOfDegree (∏ i ∈ Finset.range m, (X - C (node a h i))) m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      exact ih.mul (isMonicOfDegree_X_sub_one _)
  exact Nat.le_of_lt_succ (IsMonicOfDegree.natDegree_sub_lt (Nat.succ_ne_zero q)
    (isMonicOfDegree_X_pow ℝ _) (hm (q+1)))

theorem formula (q : ℕ) (a h x : ℝ) :
    (poly q a h).eval x = x^(q+1) - ∏ i ∈ Finset.range (q+1), (x-node a h i) := by
  simp [poly,eval_prod]

theorem nodal {i : ℕ} (hi : i ≤ q) (a h : ℝ) :
    (poly q a h).eval (node a h i) = (node a h i)^(q+1) := by
  rw [formula,Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    (show node a h i - node a h i = 0 from sub_self _),sub_zero]

theorem overshoot (hq : 1 ≤ q) (a : ℝ) (hh : 0 < h) :
    ∃ x ∈ Ioo a (node a h q), x^(q+1) < (poly q a h).eval x := by
  let x := node a h q - h/2
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hx (i : ℕ) (hi : i < q) : 0 < x - node a h i := by
    have h : (i:ℝ)+1 ≤ q := by exact_mod_cast hi
    unfold x node
    nlinarith
  refine ⟨x,⟨by unfold x node; nlinarith,by unfold x; linarith⟩,?_⟩
  rw [formula,Finset.prod_range_succ]
  have hn : x - node a h q < 0 := by unfold x; linarith
  have hh' := (mul_neg_of_pos_of_neg
    (Finset.prod_pos (fun i hi => hx i (Finset.mem_range.mp hi))) hn)
  linarith

theorem power_lip (m : ℕ) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) (1/2))
    (hv : v ∈ Icc (0:ℝ) (1/2)) : |u^m-v^m| ≤ |u-v| := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · simp [hm]
    have ht : v^m ≤ 1/2 := (pow_le_of_le_one hv.1 (by linarith [hv.2]) hm).trans hv.2
    rw [pow_succ,pow_succ,show u^m*u-v^m*v = (u^m-v^m)*u + v^m*(u-v) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_nonneg (pow_nonneg hv.1 _)]
    linarith [mul_le_mul_of_nonneg_right ih hu.1,mul_le_mul_of_nonneg_left hu.2 (abs_nonneg (u-v)),
      mul_le_mul_of_nonneg_right ht (abs_nonneg (u-v))]

end RitzPk.FitV8.Edge
