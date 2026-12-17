import RitzPk.Completion.Planar.BellmanFeedback
import RitzPk.Seeds.PlanarTrajectory

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Polynomial

variable {k : ℕ} {alpha : ℝ}

theorem linePolynomialOf_neg (p : totalDegreeSpace 1 k) :
    linePolynomialOf (-p) = -linePolynomialOf p := by
  apply polynomial_eq_of_all_evaluations
  intro t
  simp only [Polynomial.eval_neg,linePolynomialOf_eval]
  rfl

theorem linePolynomialOf_sub (p q : totalDegreeSpace 1 k) :
    linePolynomialOf (p-q) = linePolynomialOf p-linePolynomialOf q := by
  rw [sub_eq_add_neg,linePolynomialOf_add,linePolynomialOf_neg,sub_eq_add_neg]

theorem linePolynomialOf_derivative (p : totalDegreeSpace 1 k) :
    linePolynomialOf (lineDerivative p) = Polynomial.derivative (linePolynomialOf p) := by
  apply polynomial_eq_of_all_evaluations
  intro t
  rw [linePolynomialOf_eval,lineDerivative_value]

theorem linePolynomialOf_euler (hk : 0 < k) (p : totalDegreeSpace 1 k) :
    linePolynomialOf (lineEuler hk p) = X*Polynomial.derivative (linePolynomialOf p) := by
  apply polynomial_eq_of_all_evaluations
  intro t
  rw [linePolynomialOf_eval,Polynomial.eval_mul,Polynomial.eval_X,← lineDerivative_value]
  rfl

theorem linePolynomialOf_characteristic (hk : 0 < k) (center : ℝ)
    (p : totalDegreeSpace 1 k) :
    linePolynomialOf (characteristicVelocity hk center p) =
      -(X*Polynomial.derivative (linePolynomialOf p)-
        C center*Polynomial.derivative (linePolynomialOf p)) := by
  rw [characteristicVelocity,linePolynomialOf_neg,linePolynomialOf_sub,
    linePolynomialOf_euler,linePolynomialOf_smul,linePolynomialOf_derivative]

/-- One real two-by-two coefficient block of a complex eigenmode.  The
positive shifted real part forces both coefficients to vanish, whatever
the imaginary part b is. -/
theorem mode_coefficient_zero {A b u v : ℝ} (hA : 0 < A)
    (h1 : A*u-b*v=0) (h2 : b*u+A*v=0) : u=0 ∧ v=0 := by
  have h1u := congrArg (fun r : ℝ => r*u) h1
  have h2v := congrArg (fun r : ℝ => r*v) h2
  have hsum : A*(u^2+v^2)=0 := by nlinarith [h1u,h2v]
  have hsq : u^2+v^2=0 := (mul_eq_zero.mp hsum).resolve_left (ne_of_gt hA)
  have hu : u^2=0 := by nlinarith [sq_nonneg v]
  have hv : v^2=0 := by nlinarith [sq_nonneg u]
  exact ⟨sq_eq_zero_iff.mp hu,sq_eq_zero_iff.mp hv⟩

private theorem constant_polynomial_zero_of_anchor (p : Polynomial ℝ)
    (hp : p.natDegree ≤ 0) (anchor : ℝ) (ha : p.eval anchor=0) : p=0 := by
  have hc : p=C (p.coeff 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [Polynomial.coeff_C]
      simp only [Nat.succ_ne_zero,ite_false]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hc,Polynomial.eval_C] at ha
  rw [hc,ha,Polynomial.C_0]

/-- Descending full-coefficient proof.  It works for any common finite
degree bound, arbitrary characteristic center, and an arbitrary anchor.
Only nonnegative real growth is assumed; constants are removed by their
actual anchor rather than by quotienting them a second time. -/
theorem anchored_polynomial_mode_zero (N : ℕ) (p q : Polynomial ℝ)
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (center anchor a b : ℝ) (ha : 0 ≤ a)
    (hpa : p.eval anchor=0) (hqa : q.eval anchor=0)
    (he1 : -(X*derivative p-C center*derivative p)=C a*p-C b*q)
    (he2 : -(X*derivative q-C center*derivative q)=C b*p+C a*q) :
    p=0 ∧ q=0 := by
  induction N generalizing p q with
  | zero =>
      exact ⟨constant_polynomial_zero_of_anchor p hp anchor hpa,
        constant_polynomial_zero_of_anchor q hq anchor hqa⟩
  | succ N ih =>
      have hpnext : p.coeff (N+1+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hqnext : q.coeff (N+1+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 := congrArg (fun P : Polynomial ℝ => P.coeff (N+1)) he1
      have h2 := congrArg (fun P : Polynomial ℝ => P.coeff (N+1)) he2
      simp only [Polynomial.coeff_neg,Polynomial.coeff_sub,Polynomial.coeff_add,
        Polynomial.coeff_C_mul,RitzPk.Strip.coeff_euler,
        Polynomial.coeff_derivative,hpnext,hqnext,zero_mul,mul_zero,sub_zero] at h1 h2
      have hA : 0 < a+(N+1:ℝ) := by positivity
      obtain ⟨ep,eq⟩ := mode_coefficient_zero hA
        (u := p.coeff (N+1)) (v := q.coeff (N+1)) (b := b)
        (by push_cast at h1; nlinarith) (by push_cast at h2; nlinarith)
      have hp' : p.natDegree ≤ N := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro n hn
        by_cases he : n=N+1
        · simpa only [he] using ep
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hq' : q.natDegree ≤ N := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro n hn
        by_cases he : n=N+1
        · simpa only [he] using eq
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      exact ih p q hp' hq' hpa hqa he1 he2

/-- Exact semantic/formal polynomial adapter for the mode recurrence.
No state is replaced by its endpoint or highest coefficient. -/
theorem anchored_line_mode_zero (hk : 0 < k) (p q : totalDegreeSpace 1 k)
    (center anchor a b : ℝ) (ha : 0 ≤ a)
    (hpa : lineValue p anchor=0) (hqa : lineValue q anchor=0)
    (he1 : characteristicVelocity hk center p=a • p-b • q)
    (he2 : characteristicVelocity hk center q=b • p+a • q) : p=0 ∧ q=0 := by
  have h1 := congrArg linePolynomialOf he1
  have h2 := congrArg linePolynomialOf he2
  rw [linePolynomialOf_characteristic,linePolynomialOf_sub,
    linePolynomialOf_smul,linePolynomialOf_smul] at h1
  rw [linePolynomialOf_characteristic,linePolynomialOf_add,
    linePolynomialOf_smul,linePolynomialOf_smul] at h2
  obtain ⟨ep,eq⟩ := anchored_polynomial_mode_zero k (linePolynomialOf p) (linePolynomialOf q)
    (linePolynomialOf_degree p) (linePolynomialOf_degree q) center anchor a b ha
    (by simpa only [linePolynomialOf_eval] using hpa)
    (by simpa only [linePolynomialOf_eval] using hqa) h1 h2
  constructor
  · apply linePolynomialOf_injective
    simpa only [linePolynomialOf_zero] using ep
  · apply linePolynomialOf_injective
    simpa only [linePolynomialOf_zero] using eq

theorem characteristic_zero_center (hk : 0 < k) (p : totalDegreeSpace 1 k) :
    characteristicVelocity hk 0 p = -lineEuler hk p := by
  simp only [characteristicVelocity,zero_smul,sub_zero]

/-- Complete zero-cost detectability.  The two legal velocities have the
real/imaginary equations of one arbitrary complex mode.  The conclusion
kills F, q, c and H for both components, including all constants. -/
theorem zero_cost_nondecreasing_mode_zero (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (a b : ℝ) (ha0 : 0 ≤ a)
    (x y vx vy : PlanarState k alpha)
    (hlx : LegalVelocity hk x vx) (hly : LegalVelocity hk y vy)
    (hvx : vx=a • x-b • y) (hvy : vy=b • x+a • y)
    (hcx : runningCost hk x vx=0) (hcy : runningCost hk y vy=0) : x=0 ∧ y=0 := by
  have hf1 : characteristicVelocity hk alpha x.1.val=a • x.1.val-b • y.1.val := by
    exact hlx.symm.trans (congrArg (fun z : PlanarState k alpha => z.1.val) hvx)
  have hf2 : characteristicVelocity hk alpha y.1.val=b • x.1.val+a • y.1.val := by
    exact hly.symm.trans (congrArg (fun z : PlanarState k alpha => z.1.val) hvy)
  obtain ⟨exF,eyF⟩ := anchored_line_mode_zero hk x.1.val y.1.val alpha alpha a b ha0
    x.1.property y.1.property hf1 hf2
  have hx0 := (runningCost_eq_zero_iff hk ha ha' x vx).mp hcx
  have hy0 := (runningCost_eq_zero_iff hk ha ha' y vy).mp hcy
  have hq1 : characteristicVelocity hk 0 x.2.1.val=a • x.2.1.val-b • y.2.1.val := by
    rw [characteristic_zero_center]
    have h := hx0.2.1
    change vx.2.1.val+lineEuler hk x.2.1.val=0 at h
    have he := congrArg (fun z : PlanarState k alpha => z.2.1.val) hvx
    exact (add_eq_zero_iff_eq_neg.mp h).symm.trans he
  have hq2 : characteristicVelocity hk 0 y.2.1.val=b • x.2.1.val+a • y.2.1.val := by
    rw [characteristic_zero_center]
    have h := hy0.2.1
    change vy.2.1.val+lineEuler hk y.2.1.val=0 at h
    have he := congrArg (fun z : PlanarState k alpha => z.2.1.val) hvy
    exact (add_eq_zero_iff_eq_neg.mp h).symm.trans he
  obtain ⟨exq,eyq⟩ := anchored_line_mode_zero hk x.2.1.val y.2.1.val 0 1 a b ha0
    x.2.1.property y.2.1.property hq1 hq2
  have hc1 : characteristicVelocity hk 0 x.2.2.1.val=a • x.2.2.1.val-b • y.2.2.1.val := by
    rw [characteristic_zero_center]
    have h := hx0.1
    have hz : lineConstant k (alpha*lineValue (lineDerivative x.1.val) 0)=0 := by
      simp [exF,lineValue,lineConstant]
      rfl
    change vx.2.2.1.val+lineEuler hk x.2.2.1.val+
      lineConstant k (alpha*lineValue (lineDerivative x.1.val) 0)=0 at h
    rw [hz,add_zero] at h
    exact (add_eq_zero_iff_eq_neg.mp h).symm.trans
      (congrArg (fun z : PlanarState k alpha => z.2.2.1.val) hvx)
  have hc2 : characteristicVelocity hk 0 y.2.2.1.val=b • x.2.2.1.val+a • y.2.2.1.val := by
    rw [characteristic_zero_center]
    have h := hy0.1
    have hz : lineConstant k (alpha*lineValue (lineDerivative y.1.val) 0)=0 := by
      simp [eyF,lineValue,lineConstant]
      rfl
    change vy.2.2.1.val+lineEuler hk y.2.2.1.val+
      lineConstant k (alpha*lineValue (lineDerivative y.1.val) 0)=0 at h
    rw [hz,add_zero] at h
    exact (add_eq_zero_iff_eq_neg.mp h).symm.trans
      (congrArg (fun z : PlanarState k alpha => z.2.2.1.val) hvy)
  obtain ⟨exc,eyc⟩ := anchored_line_mode_zero hk x.2.2.1.val y.2.2.1.val 0 0 a b ha0
    x.2.2.1.property y.2.2.1.property hc1 hc2
  have exH := short_state_zero_of_runningCost_zero hk ha ha' x vx hcx
  have eyH := short_state_zero_of_runningCost_zero hk ha ha' y vy hcy
  constructor
  · exact Prod.ext (Subtype.ext exF)
      (Prod.ext (Subtype.ext exq) (Prod.ext (Subtype.ext exc) exH))
  · exact Prod.ext (Subtype.ext eyF)
      (Prod.ext (Subtype.ext eyq) (Prod.ext (Subtype.ext eyc) eyH))

namespace AttainedBellmanEquation

/-- The actual linear null feedback has no nonzero complex mode whose
real growth is nonnegative.  This is stronger than checking real
eigenvalues or stationary zero-cost fields. -/
theorem feedback_mode_zero (hk : 0 < k) (E : AttainedBellmanEquation (alpha := alpha) hk)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (a b : ℝ) (ha0 : 0 ≤ a)
    (x y : PlanarState k alpha)
    (hx : E.feedback hk x=a • x-b • y)
    (hy : E.feedback hk y=b • x+a • y) : x=0 ∧ y=0 := by
  obtain ⟨hcx,hcy⟩ := E.feedback_eigenmode_zero_cost hk ha ha' a b ha0 x y hx hy
  exact zero_cost_nondecreasing_mode_zero hk ha ha' a b ha0 x y
    (E.feedback hk x) (E.feedback hk y) (E.feedback_legal hk x) (E.feedback_legal hk y)
    hx hy hcx hcy

end AttainedBellmanEquation
end RitzPk.Completion.Planar
