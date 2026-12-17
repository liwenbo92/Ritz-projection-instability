import RitzPk.Seeds.StripStrictness

/-! P31 §6.3–6.4: the storage identity and the complete long-cost square.
The quotient q/(1-t) is implemented by a polynomial factor, not a
singular real-valued division at the endpoint. These identities are
before the physical collar convergence and value identification. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open Polynomial
open scoped BigOperators

def anchored (p : Polynomial ℝ) : Polynomial ℝ := (1-X)*p

def storage (p y : Polynomial ℝ) : ℝ := moment ((1-X)*p*y)

def storageRate (p y v w : Polynomial ℝ) : ℝ :=
  storage v y+storage p w

/-- f_q = dot q + t q', with q=(1-t)p and dot q=(1-t)v. -/
def transportVelocity (p v : Polynomial ℝ) : Polynomial ℝ :=
  anchored v+X*derivative (anchored p)

def correctedVelocity (p v : Polynomial ℝ) : Polynomial ℝ :=
  transportVelocity p v+p

theorem correctedVelocity_factor (p v : Polynomial ℝ) :
    correctedVelocity p v=anchored (v+X*derivative p+p) := by
  simp only [correctedVelocity,transportVelocity,anchored,derivative_mul,
    derivative_sub,derivative_one,derivative_X,zero_sub,neg_mul,one_mul]
  ring

theorem storage_symm (p y : Polynomial ℝ) : storage p y=storage y p := by
  unfold storage; congr 1; ring

theorem storage_nonneg (p : Polynomial ℝ) : 0 ≤ storage p p := by
  unfold storage moment
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  simp only [eval_mul,eval_sub,eval_one,eval_X]
  rw [mul_assoc,← pow_two]
  exact mul_nonneg (by linarith [ht.2]) (sq_nonneg _)

/-- The entire difference of the volume integrands is one derivative
plus the two differentiated storage terms. Both endpoint terms vanish. -/
theorem storage_integrand (p y v w : Polynomial ℝ) :
    correctedVelocity p v*correctedVelocity y w-
      transportVelocity p v*transportVelocity y w =
      (1-X)*v*y+(1-X)*p*w+derivative (X*(1-X)*p*y) := by
  simp only [correctedVelocity,transportVelocity,anchored,derivative_mul,
    derivative_sub,derivative_one,derivative_X,zero_sub,neg_mul,one_mul]
  ring

theorem storage_moment (p y v w : Polynomial ℝ) :
    moment (correctedVelocity p v*correctedVelocity y w)=
      moment (transportVelocity p v*transportVelocity y w)+storageRate p y v w := by
  have he := congrArg moment (storage_integrand p y v w)
  rw [moment_sub,moment_add,moment_add,moment_derivative] at he
  simp only [eval_mul,eval_sub,eval_one,eval_X,sub_self,zero_mul,mul_zero,
    sub_zero,add_zero] at he
  unfold storageRate storage
  linarith

/-- The extra top coefficient term is exactly unchanged because the
correction is in P_(k-1). No continuity of the endpoint quotient needed. -/
theorem correctedVelocity_coeff (k : ℕ) (p v : Polynomial ℝ) (hp : p.natDegree<k) :
    (correctedVelocity p v).coeff k=(transportVelocity p v).coeff k := by
  rw [correctedVelocity,coeff_add,coeff_eq_zero_of_natDegree_lt hp,add_zero]

theorem storage_identity (k : ℕ) (p y v w : Polynomial ℝ)
    (hp : p.natDegree<k) (hy : y.natDegree<k) :
    exactPair k (transportVelocity p v) (transportVelocity y w)+storageRate p y v w =
      exactPair k (correctedVelocity p v) (correctedVelocity y w) := by
  unfold exactPair
  rw [correctedVelocity_coeff k p v hp,correctedVelocity_coeff k y w hy,storage_moment]
  ring

/-- Linear in each argument on the complete polynomial spaces. -/
theorem exactPair_add_left (k : ℕ) (p q y : Polynomial ℝ) :
    exactPair k (p+q) y=exactPair k p y+exactPair k q y := by
  unfold exactPair
  rw [add_mul,moment_add,coeff_add]
  ring

theorem exactPair_add_right (k : ℕ) (p q y : Polynomial ℝ) :
    exactPair k p (q+y)=exactPair k p q+exactPair k p y := by
  rw [exactPair_symm k p (q+y),exactPair_add_left,exactPair_symm k q p,exactPair_symm k y p]

theorem exactPair_scale_right (k : ℕ) (a : ℝ) (p q : Polynomial ℝ) :
    exactPair k p (C a*q)=a*exactPair k p q := by
  rw [exactPair_symm k p (C a*q),exactPair_scale_left,exactPair_symm k q p]

theorem exactPair_sub_right (k : ℕ) (p q y : Polynomial ℝ) :
    exactPair k p (q-y)=exactPair k p q-exactPair k p y := by
  rw [exactPair_symm k p (q-y),exactPair_sub_left,exactPair_symm k q p,exactPair_symm k y p]

/-- Bilinear version of the long-cost square (6.1). This retains every
control polynomial and is not just an endpoint calculation. -/
theorem longCost_square (k : ℕ) (A B : ℝ) (hC : A+B≠0)
    (f g f' g' : Polynomial ℝ) :
    A*exactPair k g g'+B*exactPair k (g-f) (g'-f') =
      (A+B)*exactPair k (g-C (B/(A+B))*f) (g'-C (B/(A+B))*f')+
      (A*B/(A+B))*exactPair k f f' := by
  simp only [exactPair_sub_left,exactPair_sub_right,exactPair_scale_left,exactPair_scale_right]
  field_simp [hC]
  ring

theorem longCost_lower (k : ℕ) (A B : ℝ) (hA : 0<A) (hB : 0<B)
    (f g : Polynomial ℝ) :
    (A*B/(A+B))*exactPair k f f ≤
      A*exactPair k g g+B*exactPair k (g-f) (g-f) := by
  rw [longCost_square k A B (add_pos hA hB).ne']
  exact le_add_of_nonneg_left (mul_nonneg (add_pos hA hB).le (exactPair_nonneg _ _))

/-- The factors have the correct degree after applying transport. -/
theorem anchored_degree (k : ℕ) (p : Polynomial ℝ) (hp : p.natDegree<k) :
    (anchored p).natDegree≤k := by
  have h : (1-X : Polynomial ℝ).natDegree≤1 := by
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  unfold anchored
  exact (natDegree_mul_le).trans (by omega)

theorem transportVelocity_degree (k : ℕ) (p v : Polynomial ℝ)
    (hp : p.natDegree<k) (hv : v.natDegree<k) : (transportVelocity p v).natDegree≤k := by
  have hq := anchored_degree k p hp
  have hk : 0<k := by omega
  unfold transportVelocity
  apply natDegree_add_le_of_degree_le (anchored_degree k v hv)
  have hd := derivN_degree_le (anchored p) 1
  change (derivative (anchored p)).natDegree≤(anchored p).natDegree-1 at hd
  exact (natDegree_mul_le).trans (by simp only [natDegree_X]; omega)

theorem correctedVelocity_degree (k : ℕ) (p v : Polynomial ℝ)
    (hp : p.natDegree<k) (hv : v.natDegree<k) : (correctedVelocity p v).natDegree≤k :=
  natDegree_add_le_of_degree_le (transportVelocity_degree k p v hp hv) hp.le

/-- The evaluation at zero of the derivative gate is the actual qdot(0)
plus q(0). The top coefficient has not entered this scalar readout. -/
theorem correctedVelocity_zero (p v : Polynomial ℝ) :
    (correctedVelocity p v).eval 0=v.eval 0+p.eval 0 := by
  simp [correctedVelocity,transportVelocity,anchored]

/-- Pointwise mixed row (6.6) for the calibrated legal velocity. This
lemma does not assume or assert that the physical stationary limit has
already been identified with the value function. `fY` and `gY` are the
actual long controls of the comparison path; their values at zero must
be proved from its anchors and characteristic term. -/
theorem calibrated_mixedRow (k : ℕ) (hk : 0<k)
    (A B μ x : ℝ) (hC : A+B≠0)
    (p v y w gU gY : Polynomial ℝ)
    (hp : p.natDegree<k) (hy : y.natDegree<k) (hw : w.natDegree<k)
    (hgY : gY.natDegree≤k)
    (hU : correctedVelocity p v=C ((1-μ)*x)*endpointProfile k)
    (hgU : gU=C (B/(A+B))*transportVelocity p v+
      C ((B/(A+B))*μ*x)*endpointProfile k) :
    A*exactPair k gU gY+
      B*exactPair k (gU-transportVelocity p v) (gY-transportVelocity y w)+
      (A*B/(A+B))*storageRate p y v w =
      x/((k:ℝ)*(k+1:ℝ))*
        ((A*B/(A+B))*(1-μ)*(w.eval 0+y.eval 0)+
          B*μ*(gY.eval 0-(B/(A+B))*w.eval 0)) := by
  have hY := transportVelocity_degree k y w hy hw
  have hYc := correctedVelocity_degree k y w hy hw
  rw [longCost_square k A B hC]
  have he : gU-C (B/(A+B))*transportVelocity p v =
      C ((B/(A+B))*μ*x)*endpointProfile k := by rw [hgU]; ring
  rw [he,exactPair_scale_left,exactPair_sub_right,exactPair_scale_right,
    endpointProfile_rep k hk gY hgY,endpointProfile_rep k hk _ hY]
  have hstore := storage_identity k p y v w hp hy
  rw [hU,exactPair_scale_left,
    endpointProfile_rep k hk _ hYc,correctedVelocity_zero] at hstore
  have h0 : (transportVelocity y w).eval 0=w.eval 0 := by simp [transportVelocity,anchored]
  rw [h0]
  have he' : (A*B/(A+B))*exactPair k (transportVelocity p v) (transportVelocity y w)+
      (A*B/(A+B))*storageRate p y v w =
      (A*B/(A+B))*((1-μ)*x*((w.eval 0+y.eval 0)/((k:ℝ)*(k+1:ℝ)))) := by
    rw [← mul_add,hstore]
  rw [add_assoc,he']
  have hd : (k:ℝ)*(k+1:ℝ)≠0 := by positivity
  field_simp [hC,hd]
  ring

end RitzPk.Strip
