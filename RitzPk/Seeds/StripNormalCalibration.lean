import RitzPk.Seeds.StripLegendreNorm
import RitzPk.Seeds.PlanarState

/-! Full one-dimensional strip calibration in the notation of P31 §6.1.
The next module supplies the actual two-cell lifts and vertical-fibre
pairing. This module does not replace full fields by endpoint data. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open Polynomial MeasureTheory
open scoped BigOperators

def endpointOne (k : ℕ) : Polynomial ℝ := X*derivative (legendre k)
def endpointZero (k : ℕ) : Polynomial ℝ := (endpointOne k).comp (1-X)
def lead (k : ℕ) : ℝ := (legendre k).coeff k

def topScale (k : ℕ) (q : Polynomial ℝ) : ℝ := q.coeff k/((k:ℝ)*lead k)
def lowPart (k : ℕ) (q : Polynomial ℝ) : Polynomial ℝ := q-C (topScale k q)*endpointOne k

def exactPair (k : ℕ) (q y : Polynomial ℝ) : ℝ :=
  moment (q*y)+stripCoefficient k*q.coeff k*y.coeff k

theorem lead_pos (k : ℕ) : 0 < lead k := legendre_coeff_top_pos k

theorem endpointOne_degree (k : ℕ) (hk : 0 < k) : (endpointOne k).natDegree ≤ k := by
  unfold endpointOne
  have h := derivN_degree_le (legendre k) 1
  change (derivative (legendre k)).natDegree ≤ (legendre k).natDegree-1 at h
  have h' := Polynomial.natDegree_mul_le (p := (X:Polynomial ℝ)) (q := (derivative (legendre k)))
  simp only [natDegree_X] at h'
  have hl := legendre_degree_le k
  omega

theorem endpointOne_coeff_top (k : ℕ) (hk : 0 < k) :
    (endpointOne k).coeff k = (k:ℝ)*lead k := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  rw [endpointOne,Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
  simp [lead]; ring

@[simp] theorem endpointOne_zero (k : ℕ) : (endpointOne k).eval 0=0 := by simp [endpointOne]
theorem endpointOne_one (k : ℕ) (hk : 0 < k) : (endpointOne k).eval 1=(k:ℝ)*(k+1:ℝ) := by
  simp [endpointOne,legendre_derivative_one k hk]

theorem lowPart_degree (k : ℕ) (hk : 0 < k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    (lowPart k q).natDegree ≤ k-1 := by
  have hle : (lowPart k q).natDegree≤k := by
    unfold lowPart
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hq
      ((Polynomial.natDegree_C_mul_le _ _).trans (endpointOne_degree k hk)))
  have hc : (lowPart k q).coeff k=0 := by
    rw [lowPart,Polynomial.coeff_sub,Polynomial.coeff_C_mul,endpointOne_coeff_top k hk,topScale]
    have h : (k:ℝ)*lead k≠0 := (mul_pos (by exact_mod_cast hk) (lead_pos k)).ne'
    rw [div_mul_cancel₀ _ h,sub_self]
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
  intro j hj
  by_cases h : j=k
  · simpa [h] using hc
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem lowPart_reconstruct (k : ℕ) (q : Polynomial ℝ) :
    lowPart k q+C (topScale k q)*endpointOne k=q := by unfold lowPart; ring

/-- One polynomial on the WHOLE diagonal is essential to this identity.
Both endpoint equalities follow from actual matched bottom/top traces. -/
theorem endpointDerivative_pair (k : ℕ) (hk : 0 < k) (y d : Polynomial ℝ)
    (hy : y.natDegree≤k) (hd : d.natDegree≤k) (h0 : d.eval 0=y.eval 0) (h1 : d.eval 1=0) :
    moment (derivative (legendre k)*(y-d))=y.eval 1 := by
  have hdeg : (y-d).natDegree ≤ k := (Polynomial.natDegree_sub_le _ _).trans (max_le hy hd)
  have hd' := derivN_degree_le (y-d) 1
  change (derivative (y-d)).natDegree ≤ (y-d).natDegree-1 at hd'
  have horth := legendre_orthogonal k (derivative (y-d)) (by omega)
  have h := moment_ibp (legendre k) (y-d)
  rw [horth,add_zero,Polynomial.eval_sub,Polynomial.eval_sub,h0,h1,sub_self,sub_zero,
    legendre_one,one_mul,mul_zero,sub_zero] at h
  exact h

/-- Projection onto the actual top Legendre coefficient, from complete
lower-degree orthogonality. -/
theorem legendre_pair_top (k : ℕ) (hk : 0 < k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    moment (legendre k*q)=q.coeff k/(lead k*(2*(k:ℝ)+1)) := by
  let a := q.coeff k/lead k
  let p := q-C a*legendre k
  have hle : p.natDegree≤k := (Polynomial.natDegree_sub_le _ _).trans (max_le hq
    ((Polynomial.natDegree_C_mul_le _ _).trans (legendre_degree_le k)))
  have hc : p.coeff k=0 := by
    rw [show p=q-C a*legendre k from rfl,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
    change q.coeff k - (q.coeff k / lead k) * lead k = 0
    rw [div_mul_cancel₀ _ (lead_pos k).ne',sub_self]
  have hlt : p.natDegree<k := by
    by_contra! h
    have he : p.natDegree=k := le_antisymm hle h
    have hz : p≠0 := by intro hz; rw [hz, natDegree_zero] at he; omega
    exact (Polynomial.leadingCoeff_ne_zero.mpr hz) (by rw [← Polynomial.coeff_natDegree,he]; exact hc)
  have horth := legendre_orthogonal k p hlt
  have hq' : q=p+C a*legendre k := by dsimp [p]; ring
  conv_lhs => rw [hq']
  rw [mul_add,moment_add,horth,zero_add,show legendre k*(C a*legendre k)=C a*(legendre k*legendre k) by ring,
    moment_scale,legendre_norm]
  dsimp [a]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- P31 (6.S4): one integration by parts computes the exact correction
for every full top datum, not just a degree-k basis vector. -/
theorem endpoint_correction (k : ℕ) (hk : 0 < k) (y : Polynomial ℝ) (hy : y.natDegree≤k) :
    y.eval 1-moment (endpointOne k*y) = ((k:ℝ)+1)*y.coeff k/((2*(k:ℝ)+1)*lead k) := by
  have h := moment_ibp (legendre k) (X*y)
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_X,legendre_one,one_mul,
    one_mul,zero_mul,mul_zero,sub_zero] at h
  rw [show derivative (legendre k)*(X*y)=endpointOne k*y by unfold endpointOne; ring,
    Polynomial.derivative_mul,Polynomial.derivative_X,one_mul] at h
  have hd : (y+X*derivative y).natDegree≤k := by
    apply Polynomial.natDegree_add_le_of_degree_le hy
    have h' := derivN_degree_le y 1
    change (derivative y).natDegree≤y.natDegree-1 at h'
    have hm := Polynomial.natDegree_mul_le (p := (X:Polynomial ℝ)) (q := (derivative y))
    simp only [Polynomial.natDegree_X] at hm
    omega
  have hc : (y+X*derivative y).coeff k=((k:ℝ)+1)*y.coeff k := by
    obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
    rw [Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
    push_cast; ring
  rw [legendre_pair_top k hk _ hd,hc] at h
  linarith [show ((k:ℝ)+1)*y.coeff k/(lead k*(2*(k:ℝ)+1)) =
    ((k:ℝ)+1)*y.coeff k/((2*(k:ℝ)+1)*lead k) by rw [mul_comm (lead k)]]

/-- The calibrated normal pairing expressed using the exact inherited
strip coefficient. The source uses a real Legendre polynomial with
leading coefficient choose(2k,k). -/
theorem calibrated_pair_eq_exact (k : ℕ) (hk : 0 < k) (q y : Polynomial ℝ) (hy : y.natDegree≤k) :
    moment (lowPart k q*y)+topScale k q*y.eval 1=exactPair k q y := by
  have h := endpoint_correction k hk y hy
  unfold lowPart exactPair
  rw [sub_mul,moment_sub,mul_assoc,moment_scale]
  have he : moment (q*y)-topScale k q*moment (endpointOne k*y)+topScale k q*y.eval 1 =
      moment (q*y)+topScale k q*(y.eval 1-moment (endpointOne k*y)) := by ring
  rw [he,h,topScale,stripCoefficient,lead,legendre_coeff_choose]
  have hL : (Nat.choose (2*k) k:ℝ)≠0 := by
    rw [← legendre_coeff_choose]; exact (legendre_coeff_top_pos k).ne'
  field_simp [hL,show (k:ℝ)≠0 by exact_mod_cast hk.ne',show 2*(k:ℝ)+1≠0 by positivity]
  <;> ring

/-- Endpoint evaluation is represented in the complete strip form. -/
theorem endpointOne_rep (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    exactPair k (endpointOne k) q=q.eval 1 := by
  have hn : (k:ℝ)*lead k≠0 := (mul_pos (by exact_mod_cast hk) (lead_pos k)).ne'
  have hs : topScale k (endpointOne k)=1 := by rw [topScale,endpointOne_coeff_top k hk,div_self hn]
  have hl : lowPart k (endpointOne k)=0 := by simp [lowPart,hs]
  have he := calibrated_pair_eq_exact k hk (endpointOne k) q hq
  simpa [hl,hs] using he.symm

theorem endpointZero_formula (k : ℕ) : endpointZero k=C ((-1:ℝ)^(k+1))*(1-X)*derivative (legendre k) := by
  have he := congrArg Polynomial.derivative (legendre_reflect k)
  rw [Polynomial.derivative_comp,Polynomial.derivative_sub,Polynomial.derivative_one,
    Polynomial.derivative_X,zero_sub,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add] at he
  have hd : (derivative (legendre k)).comp (1-X)=C ((-1:ℝ)^(k+1))*derivative (legendre k) := by
    rw [pow_succ,C_mul]
    calc
      _ = -((-1:Polynomial ℝ)*(derivative (legendre k)).comp (1-X)) := by ring
      _ = _ := by rw [he]; simp <;> ring
  simp only [endpointZero,endpointOne,Polynomial.mul_comp,Polynomial.X_comp,hd]
  ring

theorem endpointZero_degree (k : ℕ) (hk : 0<k) : (endpointZero k).natDegree≤k := by
  rw [endpointZero_formula]
  have hd := (derivN_degree_le (legendre k) 1).trans (Nat.sub_le_sub_right (legendre_degree_le k) 1)
  have he : (1-X:Polynomial ℝ).natDegree≤1 := (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have h₁ := Polynomial.natDegree_mul_le (p := (C ((-1:ℝ)^(k+1)))) (q := (1-X))
  have h₂ := Polynomial.natDegree_mul_le (p := (C ((-1:ℝ)^(k+1))*(1-X))) (q := (derivative (legendre k)))
  simp only [Polynomial.natDegree_C,zero_add] at h₁
  change (derivative (legendre k)).natDegree≤k-1 at hd
  omega

theorem endpointZero_coeff_top (k : ℕ) (hk : 0<k) :
    (endpointZero k).coeff k= -((-1:ℝ)^(k+1))*((k:ℝ)*lead k) := by
  rw [endpointZero_formula,mul_assoc,Polynomial.coeff_C_mul,sub_mul,one_mul,Polynomial.coeff_sub,
    Polynomial.coeff_derivative,coeff_eq_zero_of_natDegree_lt (by have h:=legendre_degree_le k; omega : (legendre k).natDegree < k + 1)]
  rw [← endpointOne,endpointOne_coeff_top k hk]
  ring

/-- Direct reflected-endpoint proof via integration by parts. No
reflection of the actual two-triangle mesh is needed. -/
theorem endpointZero_rep (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    exactPair k (endpointZero k) q=q.eval 0 := by
  let σ : ℝ:=(-1:ℝ)^(k+1)
  have h := moment_ibp (legendre k) ((1-X)*q)
  rw [Polynomial.derivative_mul,Polynomial.derivative_sub,Polynomial.derivative_one,Polynomial.derivative_X,zero_sub,
    show derivative (legendre k)*((1-X)*q)=(1-X)*derivative (legendre k)*q by ring] at h
  have hder : (derivative q).natDegree≤k-1 := (derivN_degree_le q 1).trans (Nat.sub_le_sub_right hq 1)
  have hdeg : ((-1:Polynomial ℝ)*q+(1-X)*derivative q).natDegree≤k := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simpa using hq
    · have he : (1-X:Polynomial ℝ).natDegree≤1 := (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      exact (Polynomial.natDegree_mul_le (p := 1-X) (q := derivative q)).trans (by omega)
  have hcoeff : (((-1:Polynomial ℝ)*q+(1-X)*derivative q).coeff k)= -((k:ℝ)+1)*q.coeff k := by
    rw [Polynomial.coeff_add,neg_one_mul,Polynomial.coeff_neg,sub_mul,one_mul,Polynomial.coeff_sub,
      coeff_eq_zero_of_natDegree_lt (by omega : (derivative q).natDegree<k)]
    obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
    rw [Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
    push_cast; ring
  have hsign : σ*(-1:ℝ)^k = -1 := by dsimp [σ]; rw [pow_succ,mul_comm ((-1:ℝ)^k*(-1)),← mul_assoc,← mul_pow]; norm_num
  have h' : moment ((1-X)*derivative (legendre k)*q) =
      -((-1:ℝ)^k)*q.eval 0+((k:ℝ)+1)*q.coeff k/(lead k*(2*(k:ℝ)+1)) := by
    rw [legendre_pair_top k hk _ hdeg,hcoeff] at h
    simp [legendre_zero,legendre_one] at h
    rw [eq_sub_iff_add_eq.mpr h]
    ring
  unfold exactPair
  rw [endpointZero_coeff_top k hk,endpointZero_formula,mul_assoc,mul_assoc,moment_scale]
  -- Reassociate the complete polynomial product before using the full IBP identity.
  rw [show (1-X)*(derivative (legendre k)*q)=(1-X)*derivative (legendre k)*q by ring,h']
  change σ*(_)+stripCoefficient k*(-σ*((k:ℝ)*lead k))*q.coeff k=_
  rw [stripCoefficient,← legendre_coeff_choose]
  change σ*(_)+((k:ℝ)+1)/((k:ℝ)*(2*(k:ℝ)+1)*lead k^2)*(-σ*((k:ℝ)*lead k))*q.coeff k=_
  have hL : lead k≠0 := (lead_pos k).ne'
  rw [mul_add,← mul_assoc, mul_neg, hsign]
  field_simp [hL,show (k:ℝ)≠0 by exact_mod_cast hk.ne',show 2*(k:ℝ)+1≠0 by positivity]
  ring

theorem exactPair_symm (k : ℕ) (q y : Polynomial ℝ) : exactPair k q y=exactPair k y q := by
  unfold exactPair; rw [mul_comm q y]; ring

def endpointProfile (k : ℕ) : Polynomial ℝ := C (((k:ℝ)*(k+1:ℝ))⁻¹)*endpointZero k

theorem endpointZero_zero (k : ℕ) (hk : 0<k) : (endpointZero k).eval 0=(k:ℝ)*(k+1:ℝ) := by
  simp [endpointZero,Polynomial.eval_comp,endpointOne_one k hk]

theorem endpointZero_one (k : ℕ) : (endpointZero k).eval 1=0 := by simp [endpointZero,Polynomial.eval_comp]

theorem endpointProfile_values (k : ℕ) (hk : 0<k) :
    (endpointProfile k).eval 0=1 ∧ (endpointProfile k).eval 1=0 := by
  have hn : (k:ℝ)*(k+1:ℝ)≠0 := (mul_pos (by exact_mod_cast hk) (by positivity)).ne'
  simp only [endpointProfile,Polynomial.eval_mul,Polynomial.eval_C,endpointZero_zero k hk,endpointZero_one,inv_mul_cancel₀ hn,mul_zero,and_self]

theorem endpointProfile_degree (k : ℕ) (hk : 0<k) : (endpointProfile k).natDegree≤k := by
  unfold endpointProfile
  exact (Polynomial.natDegree_C_mul_le _ _).trans (endpointZero_degree k hk)

theorem exactPair_scale_left (k : ℕ) (a : ℝ) (q y : Polynomial ℝ) :
    exactPair k (C a*q) y=a*exactPair k q y := by
  unfold exactPair
  rw [mul_assoc,moment_scale,Polynomial.coeff_C_mul]; ring

theorem exactPair_sub_left (k : ℕ) (p q y : Polynomial ℝ) :
    exactPair k (p-q) y=exactPair k p y-exactPair k q y := by
  unfold exactPair
  rw [sub_mul,moment_sub,Polynomial.coeff_sub]; ring

theorem endpointProfile_rep (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    exactPair k (endpointProfile k) q=q.eval 0/((k:ℝ)*(k+1:ℝ)) := by
  rw [endpointProfile,exactPair_scale_left,endpointZero_rep k hk q hq]; ring

theorem endpointProfile_norm (k : ℕ) (hk : 0<k) :
    exactPair k (endpointProfile k) (endpointProfile k)=1/((k:ℝ)*(k+1:ℝ)) := by
  rw [endpointProfile_rep k hk _ (endpointProfile_degree k hk),(endpointProfile_values k hk).1]

theorem exactPair_nonneg (k : ℕ) (q : Polynomial ℝ) : 0≤exactPair k q q := by
  unfold exactPair moment
  have hm : 0≤∫ t in (0:ℝ)..1,(q*q).eval t :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _=>by rw [Polynomial.eval_mul]; exact mul_self_nonneg _)
  have hc : 0 ≤ stripCoefficient k := by unfold stripCoefficient; positivity
  have hs := mul_nonneg hc (mul_self_nonneg (q.coeff k))
  nlinarith

/-- Exact energy defect identity and the endpoint lower bound. Strict
positivity of the integral on a nonzero polynomial is the additional
step for uniqueness of equality. -/
theorem endpointProfile_defect (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    exactPair k (q-C (q.eval 0)*endpointProfile k) (q-C (q.eval 0)*endpointProfile k) =
      exactPair k q q-(q.eval 0)^2/((k:ℝ)*(k+1:ℝ)) := by
  let v:=endpointProfile k
  have he : exactPair k v q=q.eval 0/((k:ℝ)*(k+1:ℝ)) := endpointProfile_rep k hk q hq
  have hv : exactPair k v v=1/((k:ℝ)*(k+1:ℝ)) := endpointProfile_norm k hk
  change exactPair k (q-C (q.eval 0)*v) (q-C (q.eval 0)*v)=_
  let c:=q.eval 0
  have hcvq : exactPair k (C c*v) q=c*exactPair k v q := exactPair_scale_left k c v q
  have hcvv : exactPair k (C c*v) (C c*v)=c*(c*exactPair k v v) := by
    rw [exactPair_scale_left,exactPair_symm k v,exactPair_scale_left]
  have hright (a b z : Polynomial ℝ) : exactPair k z (a-b)=exactPair k z a-exactPair k z b := by
    rw [exactPair_symm k z,exactPair_sub_left,exactPair_symm k a z,exactPair_symm k b z]
  change exactPair k (q-C c*v) (q-C c*v)=_
  rw [exactPair_sub_left,hright,hright,exactPair_symm k q (C c*v),hcvq,hcvv,he,hv]
  dsimp [c]; ring

theorem endpointProfile_lower_bound (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    (q.eval 0)^2/((k:ℝ)*(k+1:ℝ))≤exactPair k q q := by
  have h:=exactPair_nonneg k (q-C (q.eval 0)*endpointProfile k)
  rw [endpointProfile_defect k hk q hq] at h
  linarith

end RitzPk.Strip
