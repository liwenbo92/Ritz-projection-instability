import RitzPk.Seeds.StripRodrigues

/-! The exact normalization of the Rodrigues polynomial. Derive the
beta moment and norm, and obtain the reflected endpoint representer
without assuming that reflection preserves the strip triangulation. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open Polynomial MeasureTheory
open scoped BigOperators

def betaPoly (a b : ℕ) : Polynomial ℝ := X^a*(1-X)^b

theorem beta_moment_zero (a : ℕ) : moment (betaPoly a 0) = 1/(a+1:ℝ) := by
  simp [moment,betaPoly,integral_pow]

theorem beta_derivative (a b : ℕ) :
    derivative (betaPoly (a+1) (b+1)) =
      C (a+1:ℝ)*betaPoly a (b+1)-C (b+1:ℝ)*betaPoly (a+1) b := by
  unfold betaPoly
  rw [derivative_mul,derivative_pow,derivative_pow]
  simp only [derivative_X,derivative_sub,derivative_one,zero_sub,mul_one,
    Nat.add_sub_cancel,Nat.cast_succ]
  ring

theorem beta_moment_rec (a b : ℕ) :
    (a+1:ℝ)*moment (betaPoly a (b+1))=(b+1:ℝ)*moment (betaPoly (a+1) b) := by
  have h := moment_derivative (betaPoly (a+1) (b+1))
  rw [beta_derivative,moment_sub,moment_scale,moment_scale] at h
  simp [betaPoly] at h
  exact sub_eq_zero.mp h

theorem beta_moment (a b : ℕ) :
    moment (betaPoly a b)=(a.factorial:ℝ)*(b.factorial:ℝ)/((a+b+1).factorial:ℝ) := by
  induction b generalizing a with
  | zero =>
    rw [beta_moment_zero,Nat.add_zero,Nat.factorial_succ a,Nat.factorial_zero]
    push_cast
    have h : (a.factorial:ℝ) ≠ 0 := by positivity
    have h' : (a:ℝ)+1 ≠ 0 := by positivity
    field_simp [h,h']
  | succ b ih =>
    have h := beta_moment_rec a b
    rw [ih (a+1),Nat.factorial_succ a] at h
    have he : a+1+b+1=a+(b+1)+1 := by omega
    rw [he] at h
    rw [Nat.factorial_succ b]
    push_cast at h ⊢
    apply (mul_left_cancel₀ (show (a:ℝ)+1 ≠ 0 by positivity))
    rw [h]
    ring

theorem rodBase_beta (k : ℕ) : rodBase k = C ((-1:ℝ)^k)*betaPoly k k := by
  unfold rodBase betaPoly
  rw [show (X-1:Polynomial ℝ)=C (-1:ℝ)*(1-X) by simp,mul_pow,← map_pow]
  ring

theorem derivN_top_constant (p : Polynomial ℝ) (k : ℕ) (hk : p.natDegree≤k) :
    derivN k p = C ((k.factorial:ℝ)*p.coeff k) := by
  ext j
  by_cases hj : j=0
  · subst j; rw [derivN_coeff,Polynomial.coeff_C_zero,rise_factorial]; simp
  · rw [derivN_coeff,Polynomial.coeff_C_of_ne_zero hj,
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+k),mul_zero]

/-- Exact Legendre squared norm, not a degree-uniform estimate. -/
theorem legendre_norm (k : ℕ) : moment (legendre k*legendre k)=1/(2*(k:ℝ)+1) := by
  rw [show legendre k*legendre k = C ((k.factorial:ℝ)⁻¹)*(derivN k (rodBase k)*legendre k) by rw [← mul_assoc]; rfl,
    moment_scale,repeated_ibp _ _ k (rodBase_derivatives_zero k),
    derivN_top_constant _ k (legendre_degree_le k),mul_comm (rodBase k),moment_scale,
    rodBase_beta,moment_scale,beta_moment,legendre_coeff_top,rise_factorial]
  have hs : ((-1:ℝ)^k)*(-1)^k=1 := by rw [← mul_pow]; norm_num
  have hfk : (k.factorial:ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ (k+k)]
  push_cast
  field_simp [hfk,show ((k+k).factorial:ℝ) ≠ 0 by positivity,
    show (k:ℝ)+(k:ℝ)+1 ≠ 0 by positivity,
    show 2*(k:ℝ)+1 ≠ 0 by positivity]
  nlinarith only [hs]

/-- Derivative of a reflected polynomial has the opposite sign. -/
theorem derivN_reflect (p : Polynomial ℝ) (n : ℕ) :
    derivN n (p.comp (1-X)) = C ((-1:ℝ)^n)*(derivN n p).comp (1-X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [derivN_succ,ih,derivative_mul,derivative_C,zero_mul,zero_add,derivative_comp,
      derivative_sub,derivative_one,derivative_X,zero_sub,derivN_succ,pow_succ,C_mul]
    simp

theorem rodBase_reflect (k : ℕ) : (rodBase k).comp (1-X)=rodBase k := by
  simp only [rodBase,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.X_comp,
    Polynomial.sub_comp,Polynomial.one_comp]
  rw [show (1-X-1:Polynomial ℝ)=-X by ring,neg_pow,
    show (1-X:Polynomial ℝ)=-(X-1) by ring,neg_pow]
  have hs : ((-1:Polynomial ℝ)^k)*(-1)^k=1 := by rw [← mul_pow]; norm_num
  calc
    (-1:Polynomial ℝ)^k*(X-1)^k*((-1)^k*X^k) = ((-1:Polynomial ℝ)^k*(-1)^k)*(X^k*(X-1)^k) := by ring
    _ = _ := by rw [hs,one_mul]

theorem legendre_reflect (k : ℕ) : (legendre k).comp (1-X)=C ((-1:ℝ)^k)*legendre k := by
  have h := derivN_reflect (rodBase k) k
  rw [rodBase_reflect] at h
  have hs : C ((-1:ℝ)^k)*C ((-1:ℝ)^k) = (1:Polynomial ℝ) := by
    rw [← C_mul,← mul_pow]; norm_num
  have hd : (derivN k (rodBase k)).comp (1-X)=
      C ((-1:ℝ)^k)*derivN k (rodBase k) := by
    calc
      _ = (C ((-1:ℝ)^k)*C ((-1:ℝ)^k))*(derivN k (rodBase k)).comp (1-X) := by rw [hs,one_mul]
      _ = C ((-1:ℝ)^k)*(C ((-1:ℝ)^k)*(derivN k (rodBase k)).comp (1-X)) := by ring
      _ = _ := congrArg (fun q => C ((-1:ℝ)^k)*q) h.symm
  simp only [legendre,Polynomial.mul_comp,Polynomial.C_comp,hd]
  ring

/-- At zero the Rodrigues value follows from the constant term of
(X-1)^k. This also fixes the sign of the reflected endpoint. -/
theorem legendre_zero (k : ℕ) : (legendre k).eval 0 = (-1:ℝ)^k := by
  have hc : (rodBase k).coeff k = (-1:ℝ)^k := by
    rw [rodBase,Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  rw [← Polynomial.coeff_zero_eq_eval_zero,legendre,Polynomial.coeff_C_mul,derivN_coeff,rise_factorial]
  simp only [zero_add,Nat.factorial_zero,Nat.cast_one,div_one,hc]
  field_simp [show (k.factorial:ℝ) ≠ 0 by positivity]

theorem legendre_one (k : ℕ) : (legendre k).eval 1=1 := by
  have h := congrArg (Polynomial.eval (0:ℝ)) (legendre_reflect k)
  simp [Polynomial.eval_comp,legendre_zero,← mul_pow] at h
  exact h

/-- The top coefficient of the derivative, and the value of the
endpoint representer, are deliberately distinct numbers. -/
theorem legendre_derivative_zero (k : ℕ) (hk : 0 < k) :
    (derivative (legendre k)).eval 0 = (-1:ℝ)^(k+1)*(k:ℝ)*(k+1:ℝ) := by
  have hc : (rodBase k).coeff (k+1) = (k:ℝ)*(-1:ℝ)^(k-1) := by
    rw [rodBase,Nat.add_comm k 1,Polynomial.coeff_X_pow_mul]
    have h := Polynomial.coeff_derivative ((X-1:Polynomial ℝ)^k) 0
    rw [derivative_pow,derivative_sub,derivative_X,derivative_one,
      sub_zero,mul_one,Polynomial.coeff_zero_eq_eval_zero] at h
    simpa using h.symm
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,
    legendre,Polynomial.coeff_C_mul,derivN_coeff,rise_factorial,Nat.zero_add,
    show (rodBase k).coeff (1+k) = (k:ℝ)*(-1:ℝ)^(k-1) by rw [Nat.add_comm 1 k,hc]]
  have he : k+1=(k-1)+2 := by omega
  have hf : ((1+k).factorial:ℝ)=((k:ℝ)+1)*(k.factorial:ℝ) := by
    rw [Nat.add_comm,Nat.factorial_succ]; push_cast; ring
  rw [hf,he,pow_add]
  simp
  field_simp [show (k.factorial:ℝ) ≠ 0 by positivity]

theorem legendre_derivative_one (k : ℕ) (hk : 0 < k) :
    (derivative (legendre k)).eval 1=(k:ℝ)*(k+1:ℝ) := by
  have h := congrArg Polynomial.derivative (legendre_reflect k)
  rw [Polynomial.derivative_comp,Polynomial.derivative_sub,Polynomial.derivative_one,
    Polynomial.derivative_X,zero_sub,Polynomial.derivative_mul,Polynomial.derivative_C,
    zero_mul,zero_add] at h
  have he := congrArg (Polynomial.eval (0:ℝ)) h
  simp only [Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_one,
    Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_X,sub_zero,Polynomial.eval_C,
    legendre_derivative_zero k hk] at he
  have hs : (-1:ℝ)^k*(-1)^(k+1) = -1 := by
    rw [pow_succ,← mul_assoc,← mul_pow]; norm_num
  nlinarith only [he,hs,show (-1:ℝ)^k*(-1)^(k+1)*((k:ℝ)*(k+1)) = -((k:ℝ)*(k+1)) by rw [hs,neg_one_mul]]

end RitzPk.Strip
