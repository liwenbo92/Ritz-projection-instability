import Mathlib
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open Polynomial MeasureTheory
open scoped BigOperators

/-- Iterated formal derivative, with the outer derivative applied last. -/
def derivN : ℕ → Polynomial ℝ → Polynomial ℝ
  | 0, p => p
  | n+1, p => derivative (derivN n p)

@[simp] theorem derivN_zero (p : Polynomial ℝ) : derivN 0 p = p := rfl
@[simp] theorem derivN_succ (n : ℕ) (p : Polynomial ℝ) :
    derivN (n+1) p = derivative (derivN n p) := rfl

theorem derivN_derivative (n : ℕ) (p : Polynomial ℝ) :
    derivN n (derivative p) = derivative (derivN n p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [derivN_succ,ih]

def rise (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (j+1:ℝ)*rise (j+1) n

theorem rise_pos (j n : ℕ) : 0 < rise j n := by
  induction n generalizing j with
  | zero => simp [rise]
  | succ n ih => exact mul_pos (by positivity) (ih (j+1))

theorem rise_factorial (j n : ℕ) : rise j n = ((j+n).factorial:ℝ)/(j.factorial:ℝ) := by
  induction n generalizing j with
  | zero => simp [rise, Nat.factorial_ne_zero]
  | succ n ih =>
    rw [rise,ih]
    have he : j+1+n = j+(n+1) := by omega
    rw [he,Nat.factorial_succ j,Nat.cast_mul,Nat.cast_succ]
    have h : (j.factorial:ℝ) ≠ 0 := by positivity
    have h' : (j:ℝ)+1 ≠ 0 := by positivity
    field_simp [h,h']

theorem derivN_coeff (p : Polynomial ℝ) (n j : ℕ) :
    (derivN n p).coeff j = rise j n * p.coeff (j+n) := by
  induction n generalizing j with
  | zero => simp [rise]
  | succ n ih =>
    rw [derivN_succ,Polynomial.coeff_derivative,ih,rise]
    rw [show j+1+n=j+(n+1) by omega]
    push_cast; ring

theorem derivN_eq_zero_of_degree_lt (p : Polynomial ℝ) (n : ℕ)
    (hn : p.natDegree < n) : derivN n p = 0 := by
  ext j; rw [derivN_coeff,Polynomial.coeff_zero,
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j+n),mul_zero]

theorem derivN_degree_le (p : Polynomial ℝ) (n : ℕ) :
    (derivN n p).natDegree ≤ p.natDegree-n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
  intro j hj
  rw [derivN_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j+n),mul_zero]

/-- Differentiation spends at most one order of vanishing at a fixed
endpoint. Keeping the residual polynomial avoids any division by t. -/
theorem derivN_factor (p : Polynomial ℝ) (a : ℝ) (m n : ℕ) (hn : n ≤ m) :
    ∃ q : Polynomial ℝ, derivN n ((X-C a)^m*p) = (X-C a)^(m-n)*q := by
  induction n with
  | zero => exact ⟨p,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih (by omega)
    have he : m-n=(m-(n+1))+1 := by omega
    rw [derivN_succ,hq,he,derivative_mul,derivative_pow]
    refine ⟨C ((m-(n+1)+1:ℕ):ℝ)*q+(X-C a)*derivative q,?_⟩
    simp only [derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,
      Nat.add_sub_cancel,map_natCast]
    rw [pow_succ (X-C a) (m-(n+1))]
    ring

/-- The literal Rodrigues base, monic of degree 2k. -/
def rodBase (k : ℕ) : Polynomial ℝ := X^k*(X-1)^k

def legendre (k : ℕ) : Polynomial ℝ := C ((k.factorial:ℝ)⁻¹)*derivN k (rodBase k)

theorem rodBase_monic (k : ℕ) : (rodBase k).Monic := by
  unfold rodBase
  exact (monic_X.pow _).mul ((monic_X_sub_C (1:ℝ)).pow _)

theorem rodBase_degree (k : ℕ) : (rodBase k).natDegree = 2*k := by
  have h : (X-(1:Polynomial ℝ)).Monic := by simpa using (monic_X_sub_C (1:ℝ))
  unfold rodBase
  rw [Polynomial.natDegree_mul (monic_X.pow k).ne_zero (h.pow k).ne_zero,
    Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  have h1 : (X-(1:Polynomial ℝ)).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℝ)
  rw [h1,natDegree_X,mul_one,two_mul]

theorem rodBase_derivatives_zero (k j : ℕ) (hj : j < k) :
    (derivN j (rodBase k)).eval 0 = 0 ∧ (derivN j (rodBase k)).eval 1 = 0 := by
  have hpos : k-j ≠ 0 := by omega
  obtain ⟨q,hq⟩ := derivN_factor ((X-1)^k) 0 k j hj.le
  obtain ⟨r,hr⟩ := derivN_factor (X^k) 1 k j hj.le
  constructor
  · simp only [map_zero, sub_zero] at hq
    rw [rodBase,hq]
    simp [hpos]
  · rw [show rodBase k=(X-C 1)^k*X^k by simp [rodBase]; ring,hr]
    simp [hpos]

/-- All interval integrals in this module are of actual polynomials on
[0,1]; no measure-theoretic integrability field is assumed. -/
def moment (p : Polynomial ℝ) : ℝ := ∫ x in (0:ℝ)..1, p.eval x

@[simp] theorem moment_zero : moment 0 = 0 := by simp [moment]

theorem moment_add (p q : Polynomial ℝ) : moment (p+q) = moment p+moment q := by
  unfold moment; simp only [eval_add]
  exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)

theorem moment_scale (c : ℝ) (p : Polynomial ℝ) : moment (C c*p) = c*moment p := by
  simp [moment,eval_mul,intervalIntegral.integral_const_mul]

theorem moment_sub (p q : Polynomial ℝ) : moment (p-q) = moment p-moment q := by
  unfold moment; simp only [eval_sub]
  exact intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)

theorem moment_derivative (p : Polynomial ℝ) : moment (derivative p) = p.eval 1-p.eval 0 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable _ _)

theorem moment_ibp (p q : Polynomial ℝ) :
    moment (derivative p*q)+moment (p*derivative q) = p.eval 1*q.eval 1-p.eval 0*q.eval 0 := by
  rw [← moment_add,← derivative_mul,moment_derivative,eval_mul,eval_mul]

theorem repeated_ibp (p q : Polynomial ℝ) (n : ℕ)
    (hz : ∀ j<n, (derivN j p).eval 0=0 ∧ (derivN j p).eval 1=0) :
    moment (derivN n p*q) = (-1:ℝ)^n*moment (p*derivN n q) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0,h1⟩ := hz n (by omega)
    have h := moment_ibp (derivN n p) q
    rw [h0,h1,zero_mul,zero_mul,sub_self] at h
    rw [derivN_succ]
    have h' := ih (derivative q) (fun j hj => hz j (by omega))
    rw [derivN_derivative] at h'
    rw [pow_succ]
    change moment (derivative (derivN n p)*q) = (-1:ℝ)^n*(-1)*moment (p*derivative (derivN n q))
    linarith [h,h']

/-- Complete degree < k orthogonality; no endpoint truncation. -/
theorem legendre_orthogonal (k : ℕ) (q : Polynomial ℝ) (hq : q.natDegree < k) :
    moment (legendre k*q) = 0 := by
  rw [legendre,mul_assoc,moment_scale,repeated_ibp _ _ k (rodBase_derivatives_zero k),
    derivN_eq_zero_of_degree_lt q k hq,mul_zero,moment_zero,mul_zero,mul_zero]

theorem legendre_degree_le (k : ℕ) : (legendre k).natDegree ≤ k := by
  unfold legendre
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  have h := derivN_degree_le (rodBase k) k
  rw [rodBase_degree] at h
  omega

theorem legendre_coeff_top (k : ℕ) :
    (legendre k).coeff k = (k.factorial:ℝ)⁻¹*rise k k := by
  have hc : (rodBase k).coeff (k+k)=1 := by
    rw [show k+k=2*k by omega,← rodBase_degree k,Polynomial.coeff_natDegree]
    exact rodBase_monic k
  rw [legendre,Polynomial.coeff_C_mul,derivN_coeff,hc,mul_one]

theorem legendre_coeff_top_pos (k : ℕ) : 0 < (legendre k).coeff k := by
  rw [legendre_coeff_top]
  exact mul_pos (by positivity) (rise_pos _ _)

/-- The leading coefficient in the inherited strip formula. -/
theorem legendre_coeff_choose (k : ℕ) : (legendre k).coeff k = (Nat.choose (2*k) k:ℝ) := by
  rw [legendre_coeff_top,rise_factorial,show k+k=2*k by omega]
  have h : Nat.choose (2*k) k * k.factorial * k.factorial = (2*k).factorial := by
    have hh := Nat.choose_mul_factorial_mul_factorial (show k≤2*k by omega)
    simpa [show 2*k-k=k by omega] using hh
  have hc := congrArg (fun n : ℕ => (n:ℝ)) h
  push_cast at hc
  have hn : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp [hn]
  nlinarith only [hc]

end RitzPk.Strip
