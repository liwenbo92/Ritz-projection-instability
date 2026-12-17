import RitzPk.Seeds.MomentPackets

/-! A constructive finite-difference degree proof, without a degree-drop
hypothesis in the resulting packet theorem. The integer node enumeration
uses binary words; parity balance and physical packing are separate.
No source of geometric or spectral existence is introduced here. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open Polynomial
open scoped BigOperators

/-- Divided difference without dividing by the step. In particular the
step may vanish. The recursion is Δ(x^(n+1))=(x+a)Δ(x^n)+a x^n. -/
def differenceMonomial (a : ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | n+1 => (X+C a)*differenceMonomial a n + C a*X^n

theorem differenceMonomial_eval (a x : ℝ) (n : ℕ) :
    (differenceMonomial a n).eval x = (x+a)^n-x^n := by
  induction n with
  | zero => simp [differenceMonomial]
  | succ n ih =>
    simp only [differenceMonomial,eval_add,eval_mul,eval_X,eval_C,eval_pow,ih,pow_succ]
    ring

theorem differenceMonomial_degree (a : ℝ) (n : ℕ) :
    (differenceMonomial a n).natDegree ≤ n-1 := by
  induction n with
  | zero => simp [differenceMonomial]
  | succ n ih =>
    cases n with
    | zero => simp [differenceMonomial]
    | succ m =>
      rw [differenceMonomial]
      apply Polynomial.natDegree_add_le_of_degree_le
      · apply Polynomial.natDegree_mul_le.trans
        have hX : (X + C a : Polynomial ℝ).natDegree ≤ 1 :=
          Polynomial.natDegree_add_le_of_degree_le (by simp) (by simp)
        omega
      · apply Polynomial.natDegree_mul_le.trans
        simp

def differencePolynomial (k : ℕ) (p : Polynomial ℝ) (a : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k+1), C (p.coeff j)*differenceMonomial a j

theorem differencePolynomial_degree (k : ℕ) (p : Polynomial ℝ) (a : ℝ) :
    (differencePolynomial k p a).natDegree ≤ k-1 := by
  unfold differencePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have hj' : j ≤ k := by simpa using Finset.mem_range.mp hj
  apply Polynomial.natDegree_mul_le.trans
  have h := differenceMonomial_degree a j
  simp only [Polynomial.natDegree_C,zero_add]
  omega

theorem differencePolynomial_zero (p : Polynomial ℝ) (a : ℝ) : differencePolynomial 0 p a = 0 := by
  simp [differencePolynomial,differenceMonomial]

theorem differencePolynomial_eval (k : ℕ) (p : Polynomial ℝ) (a : ℝ) (hk : p.natDegree ≤ k) (x : ℝ) :
    (differencePolynomial k p a).eval x = forwardDifference a p.eval x := by
  have hexp : p = ∑ j ∈ Finset.range (k+1), C (p.coeff j)*X^j := by
    ext j
    by_cases h : j < k+1
    · simp [Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,h,Finset.mem_range]
    · have hz : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,h,Finset.mem_range,hz]
  have he (y : ℝ) : p.eval y = ∑ j ∈ Finset.range (k+1), p.coeff j*y^j := by
    conv_lhs => rw [hexp]
    simp [Polynomial.eval_finset_sum,eval_mul,eval_pow]
  unfold differencePolynomial forwardDifference
  simp only [Polynomial.eval_finset_sum,eval_mul,eval_C,differenceMonomial_eval,mul_sub,Finset.sum_sub_distrib]
  rw [← he (x+a),← he x]

theorem packetDegreeDrop_proved : PacketDegreeDrop := by
  intro k p a hp
  refine ⟨differencePolynomial k p a,?_,differencePolynomial_degree k p a,differencePolynomial_eval k p a hp⟩
  rintro rfl
  exact differencePolynomial_zero p a

theorem binary_packet_vanishes_unconditional (k : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ k) (x : ℝ) :
    binarySignedSum p.eval (k+1) x = 0 := binary_packet_vanishes packetDegreeDrop_proved k p hp x

end RitzPk
