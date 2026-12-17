import RitzPk.Seeds.PlanarStorage

/-! P31 §6.4–6.5. Exact scalar cancellation of the polarized storage
row and a cofinal qualitative center interval for the endpoint sign.
The integrated infinite-horizon value identification is not inferred
from this pointwise calculation. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open Polynomial Set
open scoped Topology

def sigma (k:ℕ):ℝ:=(-1:ℝ)^(k+1)
def degreeWeight (k:ℕ):ℝ:=(k:ℝ)*(k+1:ℝ)

theorem sigma_sq (k:ℕ):sigma k^2=1:=by
  unfold sigma; rw [pow_two,← mul_pow]; norm_num

theorem degreeWeight_pos {k:ℕ} (hk:0<k):0<degreeWeight k:=by
  unfold degreeWeight
  have h:(0:ℝ)<k:=by exact_mod_cast hk
  positivity

/-- The unforced endpoint square of P31. The input g(0)=0 is
essential; this is not a forced-data value formula. The variables p,v
are the anchored polynomial and its velocity, not arbitrary spatial
trace derivatives. Temporal differentiation and attainment are later. -/
theorem unforced_longCost_endpoint_square (k:ℕ) (hk:0<k) (A B μ:ℝ)
    (hA:0<A) (hB:0<B) (hμ:B*μ^2=A*B/(A+B))
    (p v g:Polynomial ℝ) (hp:p.natDegree<k) (hv:v.natDegree<k)
    (hg:g.natDegree≤k) (hg0:g.eval 0=0) :
    B/degreeWeight k*(v.eval 0+μ*p.eval 0)^2 ≤
      A*exactPair k g g+B*exactPair k (g-transportVelocity p v) (g-transportVelocity p v)+
      (A*B/(A+B))*storageRate p p v v+
      2*((B*μ-A*B/(A+B))/degreeWeight k)*p.eval 0*v.eval 0 := by
  let C₀:=A+B
  let M₀:=A*B/C₀
  let f:=transportVelocity p v
  let h:=correctedVelocity p v
  let z:=g-C (B/C₀)*f
  have hc:0<C₀:=add_pos hA hB
  have hm:0<M₀:=div_pos (mul_pos hA hB) hc
  have hd:=degreeWeight_pos hk
  have hf:f.natDegree≤k:=transportVelocity_degree k p v hp hv
  have hz:z.natDegree≤k:=by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le hg
    exact (Polynomial.natDegree_C_mul_le _ _).trans hf
  have hH:h.natDegree≤k:=correctedVelocity_degree k p v hp hv
  have hz0:z.eval 0= -(B/C₀)*v.eval 0:=by
    simp [z,f,transportVelocity,anchored,hg0] <;> ring
  have hH0:h.eval 0=v.eval 0+p.eval 0:=correctedVelocity_zero p v
  have e₁:=endpointProfile_lower_bound k hk z hz
  have e₂:=endpointProfile_lower_bound k hk h hH
  change z.eval 0^2/degreeWeight k≤exactPair k z z at e₁
  change h.eval 0^2/degreeWeight k≤exactPair k h h at e₂
  rw [hz0] at e₁
  rw [hH0] at e₂
  have e₁':=mul_le_mul_of_nonneg_left e₁ hc.le
  have e₂':=mul_le_mul_of_nonneg_left e₂ hm.le
  have hsum:=add_le_add e₁' e₂'
  have hcost:A*exactPair k g g+B*exactPair k (g-f) (g-f)+M₀*storageRate p p v v=
      C₀*exactPair k z z+M₀*exactPair k h h:=by
    rw [longCost_square k A B hc.ne']
    have hs:=storage_identity k p p v v hp hp
    change exactPair k f f+storageRate p p v v=exactPair k h h at hs
    change C₀*exactPair k z z+M₀*exactPair k f f+M₀*storageRate p p v v=_
    rw [add_assoc,← mul_add,hs]
  have hμ':B*μ^2=M₀:=hμ
  have hweight:C₀*(B/C₀)^2=B-M₀:=by
    dsimp [C₀,M₀]; field_simp [hc.ne'] <;> ring
  have halg:C₀*((-(B/C₀)*v.eval 0)^2/degreeWeight k)+
      M₀*((v.eval 0+p.eval 0)^2/degreeWeight k)+
      2*((B*μ-M₀)/degreeWeight k)*p.eval 0*v.eval 0=
      B/degreeWeight k*(v.eval 0+μ*p.eval 0)^2:=by
    have hs: C₀*((-(B/C₀)*v.eval 0)^2)+M₀*(v.eval 0+p.eval 0)^2+
        2*(B*μ-M₀)*p.eval 0*v.eval 0=B*(v.eval 0+μ*p.eval 0)^2:=by
      calc
        _ = (C₀*(B/C₀)^2)*(v.eval 0)^2+M₀*(v.eval 0+p.eval 0)^2+
              2*(B*μ-M₀)*p.eval 0*v.eval 0 := by ring
        _ = B*(v.eval 0+μ*p.eval 0)^2 := by
          rw [hweight]
          linear_combination -(p.eval 0)^2*hμ'
    calc
      _ = (C₀*((-(B/C₀)*v.eval 0)^2)+M₀*(v.eval 0+p.eval 0)^2+
            2*(B*μ-M₀)*p.eval 0*v.eval 0)/degreeWeight k := by ring
      _ = _ := by rw [hs]; ring
  change B/degreeWeight k*(v.eval 0+μ*p.eval 0)^2 ≤
    A*exactPair k g g+B*exactPair k (g-f) (g-f)+M₀*storageRate p p v v+
      2*((B*μ-M₀)/degreeWeight k)*p.eval 0*v.eval 0
  rw [hcost,← halg]
  exact add_le_add_left hsum _

/-- The full scalar cancellation in (6.6); `ydot` and `xdot` denote the
actual endpoint velocities, not spatial derivatives of trace polynomials. -/
theorem mixedRow_scalar_cancel (A B μ M₀ θ D x y ydot bY xdot:ℝ)
    (hD:D≠0) (hθ:M₀+B*θ=B) (hμ:B*μ^2=M₀) (hx:xdot= -μ*x) :
    x/D*(M₀*(1-μ)*(ydot+y)+B*μ*(bY-θ*ydot))=
      -((B*μ-M₀)/D)*(xdot*y+x*ydot)+(B*μ/D)*x*bY := by
  rw [hx]
  field_simp [hD]
  have h1:M₀*(1-μ)-B*μ*θ= -(B*μ-M₀):=by linear_combination -μ*hθ
  have h2:M₀*(1-μ)= (B*μ-M₀)*μ:=by linear_combination -hμ
  linear_combination (x*ydot)*h1+(x*y)*h2

/-- The endpoint of the corrected polynomial characteristic velocity is
independent of the top coefficient of the trace. -/
theorem longControl_eval_zero (c cdot bF:Polynomial ℝ) (hc:cdot.eval 0=0) :
    (cdot+X*derivative c+bF).eval 0=bF.eval 0:=by simp [hc]

/-- Pointwise row in the source's exact derivative form, with the
comparison anchor supplied by `longControl_eval_zero`. -/
theorem calibrated_mixedRow_cancel (k:ℕ) (hk:0<k) (A B μ x xdot bY:ℝ)
    (hC:A+B≠0) (hμ:B*μ^2=A*B/(A+B)) (hx:xdot= -μ*x)
    (p v y w gU gY:Polynomial ℝ) (hp:p.natDegree<k) (hy:y.natDegree<k)
    (hw:w.natDegree<k) (hgY:gY.natDegree≤k)
    (hU:correctedVelocity p v=C ((1-μ)*x)*endpointProfile k)
    (hgU:gU=C (B/(A+B))*transportVelocity p v+C ((B/(A+B))*μ*x)*endpointProfile k)
    (hanchor:gY.eval 0=bY) :
    A*exactPair k gU gY+B*exactPair k (gU-transportVelocity p v) (gY-transportVelocity y w)+
      (A*B/(A+B))*storageRate p y v w =
      -((B*μ-A*B/(A+B))/degreeWeight k)*(xdot*y.eval 0+x*w.eval 0)+
        (B*μ/degreeWeight k)*x*bY := by
  rw [calibrated_mixedRow k hk A B μ x hC p v y w gU gY hp hy hw hgY hU hgU,hanchor]
  have hθ:A*B/(A+B)+B*(B/(A+B))=B:=by field_simp [hC]
  exact mixedRow_scalar_cancel A B μ (A*B/(A+B)) (B/(A+B)) (degreeWeight k)
    x (y.eval 0) (w.eval 0) bY xdot (degreeWeight_pos hk).ne' hθ hμ hx

/-- The actual derivative of K₁ at zero has the sign needed for (6.10).
No assumption that the physically constructed receiver already exists. -/
theorem endpointOne_derivative_zero (k:ℕ) (hk:0<k) :
    (derivative (endpointOne k)).eval 0=sigma k*degreeWeight k := by
  rw [endpointOne,derivative_mul,derivative_X]
  simp [legendre_derivative_zero k hk,sigma,degreeWeight,mul_assoc]

theorem signed_endpoint_derivative_zero (k:ℕ) (hk:0<k) :
    sigma k*(derivative (endpointOne k)).eval 0=degreeWeight k := by
  rw [endpointOne_derivative_zero k hk,← mul_assoc,← pow_two,sigma_sq,one_mul]

/-- Cofinal center choice for each fixed degree. Intersect this
interval with the geometric sign interval before selecting u, η, ζ, ε. -/
theorem endpoint_center_interval (k:ℕ) (hk:0<k) :
    ∃ a>0, a≤1/3 ∧ ∀ α, 0<α → α<a →
      ∀ t∈Icc (0:ℝ) α, degreeWeight k/2 ≤ sigma k*(derivative (endpointOne k)).eval t := by
  let U:Set ℝ:={t | degreeWeight k/2<sigma k*(derivative (endpointOne k)).eval t}
  have hU:IsOpen U:=isOpen_lt continuous_const (continuous_const.mul (derivative (endpointOne k)).continuous)
  have hz:(0:ℝ)∈U:=by
    change degreeWeight k/2<sigma k*(derivative (endpointOne k)).eval 0
    rw [signed_endpoint_derivative_zero k hk]; linarith [degreeWeight_pos hk]
  obtain ⟨r,hr,hsub⟩:=Metric.isOpen_iff.mp hU 0 hz
  refine ⟨min r (1/3),lt_min hr (by norm_num),min_le_right _ _,?_⟩
  intro α ha hα t ht
  have ht':t∈Metric.ball (0:ℝ) r:=by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (hα.trans_le (min_le_left _ _))
  exact (hsub ht').le

/-- Pointwise positive signed integrand of the source moment (6.8).
The remaining integration and characteristic path identification are
separate: positivity of a coefficient is not a physical spectral limit. -/
theorem characteristic_signed_integrand (k:ℕ) (α r:ℝ) (ha:0≤α)
    (hr:r∈Icc (0:ℝ) 1)
    (hcenter:∀ t∈Icc (0:ℝ) α,degreeWeight k/2 ≤ sigma k*(derivative (endpointOne k)).eval t) :
    degreeWeight k/2 ≤ sigma k*(derivative (endpointOne k-C ((endpointOne k).eval α))).eval (α*(1-r)) := by
  rw [derivative_sub,derivative_C,sub_zero]
  apply hcenter
  exact ⟨mul_nonneg ha (by linarith [hr.2]),by nlinarith [mul_nonneg ha hr.1]⟩

end RitzPk.Strip
