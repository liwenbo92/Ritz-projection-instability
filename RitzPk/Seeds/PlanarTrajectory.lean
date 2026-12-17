import RitzPk.Seeds.PlanarMixedFinish
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The actual attaining long-sector trajectory of P31 (4.3)/(6.5).
Use scalar coefficients on a fixed finite set. No general matrix ODE or
stability assertion is assumed, and no differentiation of a polynomial
as a normed-space-valued path is needed. Time derivatives below are
coefficientwise, distinct from the spatial polynomial derivative. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open Polynomial Filter
open scoped BigOperators Topology

/-- A complete finite polynomial coefficient vector, including the top mode. -/
def finitePoly (n : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range n, C (a j)*X^j

theorem finitePoly_coeff (n j : ℕ) (a : ℕ → ℝ) :
    (finitePoly n a).coeff j = if j<n then a j else 0 := by
  classical
  by_cases h:j<n <;> simp [finitePoly,Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,h,Finset.mem_range]

theorem finitePoly_degree (n : ℕ) (a : ℕ → ℝ) : (finitePoly n a).natDegree ≤ n-1 := by
  unfold finitePoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  apply (Polynomial.natDegree_mul_le).trans
  simp only [Polynomial.natDegree_C,zero_add]
  rw [Polynomial.natDegree_X_pow]; have := Finset.mem_range.mp hj; omega

theorem finitePoly_reconstruct (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree<n) :
    finitePoly n p.coeff=p := by
  ext j; rw [finitePoly_coeff]; split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Euler generator is diagonal on the *whole* polynomial space. -/
theorem coeff_euler (p : Polynomial ℝ) (j : ℕ) :
    (X*derivative p).coeff j=(j:ℝ)*p.coeff j := by
  cases j with
  | zero => simp
  | succ j => rw [Polynomial.coeff_X_mul,Polynomial.coeff_derivative]; push_cast; ring

/-- The normalized endpoint profile is literally (1-X) times a
polynomial of degree < k. Its value at zero is 1. -/
def profileFactor (k : ℕ) : Polynomial ℝ :=
  C (((k:ℝ)*(k+1:ℝ))⁻¹ * sigma k)*derivative (legendre k)

theorem profileFactor_anchor (k : ℕ) : anchored (profileFactor k)=endpointProfile k := by
  rw [endpointProfile,endpointZero_formula]
  unfold anchored profileFactor sigma
  rw [C_mul]; ring

theorem profileFactor_degree (k : ℕ) (hk : 0<k) : (profileFactor k).natDegree<k := by
  have h := derivN_degree_le (legendre k) 1
  change (derivative (legendre k)).natDegree ≤ (legendre k).natDegree-1 at h
  have h' := legendre_degree_le k
  have h'' := Polynomial.natDegree_mul_le (p := (C (((k:ℝ)*(k+1:ℝ))⁻¹ * sigma k))) (q := (derivative (legendre k)))
  rw [Polynomial.natDegree_C,zero_add] at h''
  exact lt_of_le_of_lt h'' (by omega)

@[simp] theorem profileFactor_zero (k : ℕ) (hk : 0<k) : (profileFactor k).eval 0=1 := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval 0) (profileFactor_anchor k)
  simpa [anchored,(endpointProfile_values k hk).1] using h

/-- A single nonresonant exponentially forced scalar equation.
The difference of exponentials vanishes at time zero. -/
def decMode (a s : ℝ) : ℝ := Real.exp (-a*s)

def forcedMode (a b s : ℝ) : ℝ := (decMode b s-decMode a s)/(a-b)

@[simp] theorem decMode_zero (a : ℝ) : decMode a 0=1 := by simp [decMode]
@[simp] theorem forcedMode_zero (a b : ℝ) : forcedMode a b 0=0 := by simp [forcedMode]

theorem decMode_deriv (a s : ℝ) : HasDerivAt (decMode a) (-a*decMode a s) s := by
  unfold decMode
  convert ((hasDerivAt_id' s).const_mul (-a)).exp using 1 <;> first | rfl | ring

theorem forcedMode_deriv (a b s : ℝ) (hab : a≠b) :
    HasDerivAt (forcedMode a b) (decMode b s-a*forcedMode a b s) s := by
  unfold forcedMode
  convert ((decMode_deriv b s).sub (decMode_deriv a s)).div_const (a-b) using 1 <;> try rfl
  field_simp [sub_ne_zero.mpr hab]; ring

theorem decMode_tendsto_zero (a : ℝ) (ha : 0<a) : Tendsto (decMode a) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => -a*s) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop (-b/a)] with s hs
    have h' := mul_le_mul_of_nonneg_left hs ha.le
    have he : a*(-b/a) = -b := by field_simp [ha.ne']
    rw [he] at h'
    linarith
  exact Real.tendsto_exp_atBot.comp h

/-- Elementary exponential envelope used instead of a norm on the
whole infinite polynomial ring. -/
theorem decMode_le (a b s : ℝ) (hab : b≤a) (hs : 0 ≤ s) : decMode a s≤decMode b s := by
  unfold decMode; apply Real.exp_le_exp.mpr; nlinarith

theorem forcedMode_abs_le (a b ν s : ℝ) (ha : ν≤a) (hb : ν≤b) (hs : 0 ≤ s) :
    |forcedMode a b s|≤(2/|a-b|)*decMode ν s := by
  rw [forcedMode,abs_div]
  have ha0 : 0<decMode a s := Real.exp_pos _
  have hb0 : 0<decMode b s := Real.exp_pos _
  have hν0 : 0<decMode ν s := Real.exp_pos _
  have h' : |decMode b s-decMode a s|≤2*decMode ν s := by
    apply abs_le.mpr
    constructor <;> linarith [decMode_le a ν s ha hs,decMode_le b ν s hb hs]
  calc
    _ ≤ (2*decMode ν s)/|a-b| := div_le_div_of_nonneg_right h' (abs_nonneg (a-b))
    _ = (2/|a-b|)*decMode ν s := by ring

/-- p=q/(1-t) in the unforced sector, with *all* coefficients below k.
The parameter μ lies in (0,1), so no denominator in p is resonant. -/
def qFactorCoeff (k : ℕ) (μ : ℝ) (p0 : Polynomial ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  p0.coeff j*decMode (j+1:ℝ) s+
    (1-μ)*p0.eval 0*(profileFactor k).coeff j*forcedMode (j+1:ℝ) μ s

def qFactorPath (k : ℕ) (μ : ℝ) (p0 : Polynomial ℝ) (s : ℝ) : Polynomial ℝ :=
  finitePoly k (fun j => qFactorCoeff k μ p0 j s)

def endpointPath (μ : ℝ) (p0 : Polynomial ℝ) (s : ℝ) : ℝ := p0.eval 0*decMode μ s

def qFactorVel (k : ℕ) (μ : ℝ) (p0 : Polynomial ℝ) (s : ℝ) : Polynomial ℝ :=
  C ((1-μ)*endpointPath μ p0 s)*profileFactor k-
    X*derivative (qFactorPath k μ p0 s)-qFactorPath k μ p0 s

theorem qFactorPath_degree (k : ℕ) (hk : 0<k) (μ : ℝ) (p0 : Polynomial ℝ) (s : ℝ) :
    (qFactorPath k μ p0 s).natDegree<k := by
  exact lt_of_le_of_lt (finitePoly_degree _ _) (by omega)

theorem qFactorPath_initial (k : ℕ) (μ : ℝ) (p0 : Polynomial ℝ) (hp : p0.natDegree<k) :
    qFactorPath k μ p0 0=p0 := by
  unfold qFactorPath
  simp only [qFactorCoeff,decMode_zero,forcedMode_zero,mul_one,mul_zero,add_zero]
  exact finitePoly_reconstruct k p0 hp

theorem qFactorCoeff_deriv (k : ℕ) (μ : ℝ) (hμ : μ<1) (p0 : Polynomial ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (qFactorCoeff k μ p0 j)
      ((1-μ)*endpointPath μ p0 s*(profileFactor k).coeff j-
        (j+1:ℝ)*qFactorCoeff k μ p0 j s) s := by
  have hj : 0≤(j:ℝ) := Nat.cast_nonneg _
  have hne : (j+1:ℝ)≠μ := by linarith
  unfold qFactorCoeff endpointPath
  convert (((decMode_deriv (j+1:ℝ) s).const_mul (p0.coeff j)).add
    ((forcedMode_deriv (j+1:ℝ) μ s hne).const_mul ((1-μ)*p0.eval 0*(profileFactor k).coeff j))) using 1 <;> first | rfl | ring

theorem qFactorVel_coeff (k : ℕ) (μ : ℝ) (p0 : Polynomial ℝ) (j : ℕ) (s : ℝ) :
    (qFactorVel k μ p0 s).coeff j =
      (1-μ)*endpointPath μ p0 s*(profileFactor k).coeff j-
        (j+1:ℝ)*(qFactorPath k μ p0 s).coeff j := by
  rw [qFactorVel,coeff_sub,coeff_sub,coeff_C_mul,coeff_euler]; ring

/-- Time derivative of each coefficient, including the identically zero
coefficients outside the admitted finite space. -/
theorem qFactorPath_deriv (k : ℕ) (hk : 0<k) (μ : ℝ) (hμ : μ<1)
    (p0 : Polynomial ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun r => (qFactorPath k μ p0 r).coeff j) ((qFactorVel k μ p0 s).coeff j) s := by
  rw [qFactorVel_coeff]
  simp only [qFactorPath,finitePoly_coeff]
  by_cases hj : j<k
  · simp only [if_pos hj]; exact qFactorCoeff_deriv k μ hμ p0 j s
  · simp only [if_neg hj]
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (profileFactor_degree k hk) (Nat.le_of_not_gt hj))]
    simpa using hasDerivAt_const s (0:ℝ)

theorem qFactorPath_endpoint (k : ℕ) (hk : 0<k) (μ : ℝ) (hμ : μ<1) (p0 : Polynomial ℝ) (s : ℝ) :
    (qFactorPath k μ p0 s).eval 0=endpointPath μ p0 s := by
  rw [← coeff_zero_eq_eval_zero,qFactorPath,finitePoly_coeff,if_pos hk,qFactorCoeff]
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,profileFactor_zero k hk]
  unfold forcedMode endpointPath
  field_simp [show 1-μ≠0 by linarith]; ring

theorem qFactorVel_endpoint (k : ℕ) (hk : 0<k) (μ : ℝ) (hμ : μ<1) (p0 : Polynomial ℝ) (s : ℝ) :
    (qFactorVel k μ p0 s).eval 0= -μ*endpointPath μ p0 s := by
  simp [qFactorVel,profileFactor_zero k hk,qFactorPath_endpoint k hk μ hμ]; ring

theorem qFactor_corrected (k : ℕ) (μ : ℝ) (p0 : Polynomial ℝ) (s : ℝ) :
    correctedVelocity (qFactorPath k μ p0 s) (qFactorVel k μ p0 s)=
      C ((1-μ)*endpointPath μ p0 s)*endpointProfile k := by
  rw [correctedVelocity_factor,qFactorVel]
  have h : C ((1-μ)*endpointPath μ p0 s)*profileFactor k-
      X*derivative (qFactorPath k μ p0 s)-qFactorPath k μ p0 s+
      X*derivative (qFactorPath k μ p0 s)+qFactorPath k μ p0 s =
      C ((1-μ)*endpointPath μ p0 s)*profileFactor k := by ring
  rw [h,← profileFactor_anchor]; unfold anchored; ring

/-- The legal common long control, not a projection to its endpoint. -/
def unforcedControl (k : ℕ) (θ μ : ℝ) (p0 : Polynomial ℝ) (s : ℝ) : Polynomial ℝ :=
  C θ*(C (endpointPath μ p0 s)*endpointProfile k-qFactorPath k μ p0 s)

theorem unforcedControl_anchor (k : ℕ) (hk : 0<k) (θ μ : ℝ) (hμ : μ<1) (p0 : Polynomial ℝ) (s : ℝ) :
    (unforcedControl k θ μ p0 s).eval 0=0 := by
  simp [unforcedControl,(endpointProfile_values k hk).1,qFactorPath_endpoint k hk μ hμ]

theorem unforcedControl_calibrated (k : ℕ) (θ μ : ℝ) (p0 : Polynomial ℝ) (s : ℝ) :
    unforcedControl k θ μ p0 s =
      C θ*transportVelocity (qFactorPath k μ p0 s) (qFactorVel k μ p0 s)+
      C (θ*μ*endpointPath μ p0 s)*endpointProfile k := by
  have h := qFactor_corrected k μ p0 s
  rw [correctedVelocity] at h
  unfold unforcedControl
  rw [show transportVelocity (qFactorPath k μ p0 s) (qFactorVel k μ p0 s) =
    C ((1-μ)*endpointPath μ p0 s)*endpointProfile k-qFactorPath k μ p0 s from eq_sub_of_add_eq h]
  simp only [map_mul,map_sub,map_one]
  ring

end RitzPk.Strip
