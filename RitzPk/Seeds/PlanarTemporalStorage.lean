import RitzPk.Seeds.PlanarCommonTrajectory

/-! Differentiate the actual storage integral through finite polynomial
coefficients. This avoids differentiating an improper space/time integral
without domination. The finite-time verification applies to the complete
unforced long sector, not arbitrary forced data or the physical cap limit. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open Polynomial Filter
open scoped BigOperators Topology

theorem moment_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    moment (∑ i ∈ s, f i)=∑ i ∈ s,moment (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi,moment_add,ih]

/-- Fixed moment matrix of the exact storage form. -/
def storageKernel (i j : ℕ) : ℝ := moment ((1-X)*X^i*X^j)

theorem storage_finite (n m : ℕ) (p y : Polynomial ℝ) (hp : p.natDegree<n) (hy : y.natDegree < m) :
    storage p y=∑ i ∈ Finset.range n,∑ j ∈ Finset.range m,
      p.coeff i*y.coeff j*storageKernel i j := by
  conv_lhs => rw [← finitePoly_reconstruct n p hp,← finitePoly_reconstruct m y hy]
  unfold storage finitePoly
  simp only [Finset.mul_sum,Finset.sum_mul,moment_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  have he : (1-X)*(C (p.coeff i)*X^i)*(C (y.coeff j)*X^j)=
      C (p.coeff i*y.coeff j)*((1-X)*X^i*X^j) := by rw [C_mul]; ring
  rw [he,moment_scale,storageKernel]

theorem storage_derivative (n m : ℕ) (p y : ℝ → Polynomial ℝ) (v w : Polynomial ℝ) (s : ℝ)
    (hp : ∀ r,(p r).natDegree<n) (hy : ∀ r,(y r).natDegree < m)
    (hv : v.natDegree<n) (hw : w.natDegree < m)
    (hdp : ∀ i,HasDerivAt (fun r => (p r).coeff i) (v.coeff i) s)
    (hdy : ∀ j,HasDerivAt (fun r => (y r).coeff j) (w.coeff j) s) :
    HasDerivAt (fun r => storage (p r) (y r)) (storageRate (p s) (y s) v w) s := by
  have he : (fun r => storage (p r) (y r)) = fun r =>
      ∑ i ∈ Finset.range n,∑ j ∈ Finset.range m,(p r).coeff i*(y r).coeff j*storageKernel i j := by
    funext r; exact storage_finite n m (p r) (y r) (hp r) (hy r)
  rw [he,storageRate,storage_finite n m v (y s) hv (hy s),storage_finite n m (p s) w (hp s) hw]
  have h (i j : ℕ) := ((hdp i).mul (hdy j)).mul_const (storageKernel i j)
  simp only [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i hi
  apply HasDerivAt.fun_sum
  intro j hj
  convert h i j using 1 <;> first | rfl | ring

/-- The time derivative of the endpoint is the zero coefficient. -/
theorem endpoint_derivative (p : ℝ → Polynomial ℝ) (v : Polynomial ℝ) (s : ℝ)
    (h : HasDerivAt (fun r => (p r).coeff 0) (v.coeff 0) s) :
    HasDerivAt (fun r => (p r).eval 0) (v.eval 0) s := by
  simpa only [coeff_zero_eq_eval_zero] using h

def longCost (k : ℕ) (A B : ℝ) (p v g : Polynomial ℝ) : ℝ :=
  A*exactPair k g g+B*exactPair k (g-transportVelocity p v) (g-transportVelocity p v)

def unforcedValue (k : ℕ) (A B μ : ℝ) (p : Polynomial ℝ) : ℝ :=
  (A*B/(A+B))*storage p p+((B*μ-A*B/(A+B))/degreeWeight k)*(p.eval 0)^2

def unforcedValueRate (k : ℕ) (A B μ : ℝ) (p v : Polynomial ℝ) : ℝ :=
  (A*B/(A+B))*storageRate p p v v+
    2*((B*μ-A*B/(A+B))/degreeWeight k)*p.eval 0*v.eval 0

theorem unforcedValue_derivative (k : ℕ) (A B μ : ℝ) (p : ℝ → Polynomial ℝ) (v : Polynomial ℝ) (s : ℝ)
    (hp : ∀ r,(p r).natDegree<k) (hv : v.natDegree<k)
    (hdp : ∀ i,HasDerivAt (fun r => (p r).coeff i) (v.coeff i) s) :
    HasDerivAt (fun r => unforcedValue k A B μ (p r)) (unforcedValueRate k A B μ (p s) v) s := by
  have h := storage_derivative k k p p v v s hp hp hv hv hdp hdp
  have h0 := endpoint_derivative p v s (hdp 0)
  unfold unforcedValue unforcedValueRate
  convert (h.const_mul (A*B/(A+B))).add ((h0.pow 2).const_mul ((B*μ-A*B/(A+B))/degreeWeight k)) using 1 <;> try rfl
  ring

theorem qFactorVel_degree (k : ℕ) (hk : 0<k) (μ : ℝ) (p0 : Polynomial ℝ) (s : ℝ) :
    (qFactorVel k μ p0 s).natDegree<k := by
  have h := qFactorPath_degree k hk μ p0 s
  have hEulerEq : X*derivative (qFactorPath k μ p0 s)=
      finitePoly k (fun j => (j:ℝ)*(qFactorPath k μ p0 s).coeff j) := by
    ext j; rw [coeff_euler,finitePoly_coeff]; by_cases hj:j<k
    · simp [hj]
    · rw [if_neg hj,coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le h (Nat.le_of_not_gt hj)),mul_zero]
  have hEuler : (X*derivative (qFactorPath k μ p0 s)).natDegree<k := by
    rw [hEulerEq]; exact lt_of_le_of_lt (finitePoly_degree _ _) (by omega)
  have hprof : (C ((1-μ)*endpointPath μ p0 s)*profileFactor k).natDegree<k :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (profileFactor_degree k hk)
  unfold qFactorVel
  exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt
    (lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hprof hEuler)) h)

/-- Equality in the unforced storage square at the literal calibrated
path. All highest modes are included in exactPair. -/
theorem calibrated_path_cost_identity (k : ℕ) (hk : 0<k) (A B μ : ℝ)
    (hA : 0<A) (hB : 0<B) (hμeq : B*μ^2=A*B/(A+B)) (hμ : μ<1)
    (p0 : Polynomial ℝ) (s : ℝ) :
    longCost k A B (qFactorPath k μ p0 s) (qFactorVel k μ p0 s)
      (unforcedControl k (B/(A+B)) μ p0 s)+
      unforcedValueRate k A B μ (qFactorPath k μ p0 s) (qFactorVel k μ p0 s)=0 := by
  let p := qFactorPath k μ p0 s
  let v := qFactorVel k μ p0 s
  let x := endpointPath μ p0 s
  let f := transportVelocity p v
  let g := unforcedControl k (B/(A+B)) μ p0 s
  have hC : A+B≠0 := (add_pos hA hB).ne'
  have hd : degreeWeight k≠0 := (degreeWeight_pos hk).ne'
  have hcal : g-C (B/(A+B))*f=C ((B/(A+B))*μ*x)*endpointProfile k := by
    rw [show g=C (B/(A+B))*f+C ((B/(A+B))*μ*x)*endpointProfile k from
      unforcedControl_calibrated k (B/(A+B)) μ p0 s]; ring
  have hcorrect : correctedVelocity p v=C ((1-μ)*x)*endpointProfile k := qFactor_corrected k μ p0 s
  have hstore := storage_identity k p p v v (qFactorPath_degree k hk μ p0 s) (qFactorPath_degree k hk μ p0 s)
  have hstorage : exactPair k f f+storageRate p p v v=((1-μ)*x)^2/degreeWeight k := by
    rw [hstore,hcorrect,exactPair_scale_left,exactPair_scale_right,endpointProfile_norm k hk]
    unfold degreeWeight; ring
  have hx : p.eval 0=x := qFactorPath_endpoint k hk μ hμ p0 s
  have hv : v.eval 0= -μ*x := qFactorVel_endpoint k hk μ hμ p0 s
  have hnorm : exactPair k (endpointProfile k) (endpointProfile k)=1/degreeWeight k := endpointProfile_norm k hk
  change A*exactPair k g g+B*exactPair k (g-f) (g-f)+
    ((A*B/(A+B))*storageRate p p v v+2*((B*μ-A*B/(A+B))/degreeWeight k)*p.eval 0*v.eval 0)=0
  rw [longCost_square k A B hC,hcal,exactPair_scale_left,exactPair_scale_right,hnorm,hx,hv]
  rw [show exactPair k f f = ((1-μ)*x)^2/degreeWeight k-storageRate p p v v by linarith [hstorage]]
  -- First use the exact coefficient relation; then the scalar square cancels.
  have htheta : (A+B)*(B/(A+B))^2=B-A*B/(A+B) := by field_simp [hC]; ring
  calc
    _ = ((B-A*B/(A+B))*μ^2+(A*B/(A+B))*(1-μ)^2-
      2*(B*μ-A*B/(A+B))*μ)*x^2/degreeWeight k := by
        rw [← htheta]; ring
    _ = 0 := by rw [show (B-A*B/(A+B))*μ^2+(A*B/(A+B))*(1-μ)^2-
      2*(B*μ-A*B/(A+B))*μ=A*B/(A+B)-B*μ^2 by ring,← hμeq,sub_self]; simp

/-- A finite-horizon verification for *any* legal unforced long-sector
path. The continuity premise is the ordinary legal trajectory condition,
not an energy inequality. The physical Bellman equation is not used. -/
theorem unforced_finite_time_lower (k : ℕ) (hk : 0<k) (A B μ T : ℝ) (hT : 0≤T)
    (hA : 0<A) (hB : 0<B) (hμeq : B*μ^2=A*B/(A+B))
    (p v g : ℝ → Polynomial ℝ) (hp : ∀ s,(p s).natDegree<k) (hv : ∀ s,(v s).natDegree<k)
    (hg : ∀ s,(g s).natDegree≤k) (hg0 : ∀ s,(g s).eval 0=0)
    (hd : ∀ s j,HasDerivAt (fun r => (p r).coeff j) ((v s).coeff j) s)
    (hcost : Continuous (fun s => longCost k A B (p s) (v s) (g s)))
    (hrate : Continuous (fun s => unforcedValueRate k A B μ (p s) (v s))) :
    unforcedValue k A B μ (p 0)-unforcedValue k A B μ (p T) ≤
      ∫ s in (0:ℝ)..T,longCost k A B (p s) (v s) (g s) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => unforcedValue_derivative k A B μ p (v s) s hp (hv s) (hd s)) (hrate.intervalIntegrable 0 T)
  have hnon : 0≤∫ s in (0:ℝ)..T,longCost k A B (p s) (v s) (g s)+unforcedValueRate k A B μ (p s) (v s) := by
    apply intervalIntegral.integral_nonneg hT
    intro s hs
    have h := unforced_longCost_endpoint_square k hk A B μ hA hB hμeq (p s) (v s) (g s) (hp s) (hv s) (hg s) (hg0 s)
    have h0 : 0≤B/degreeWeight k*((v s).eval 0+μ*(p s).eval 0)^2 := by unfold degreeWeight; positivity
    unfold longCost unforcedValueRate; linarith
  rw [intervalIntegral.integral_add (hcost.intervalIntegrable 0 T) (hrate.intervalIntegrable 0 T),hftc] at hnon
  linarith

/-- The finite-time attained equality is separate from identifying the
selected limiting response with this unforced value. -/
theorem calibrated_finite_time_value (k : ℕ) (hk : 0<k) (A B μ T : ℝ)
    (hA : 0<A) (hB : 0<B) (hμeq : B*μ^2=A*B/(A+B)) (hμ : μ<1)
    (p0 : Polynomial ℝ) (hp0 : p0.natDegree<k)
    (hrate : Continuous (fun s => unforcedValueRate k A B μ (qFactorPath k μ p0 s) (qFactorVel k μ p0 s))) :
    (∫ s in (0:ℝ)..T,longCost k A B (qFactorPath k μ p0 s) (qFactorVel k μ p0 s)
      (unforcedControl k (B/(A+B)) μ p0 s)) =
      unforcedValue k A B μ p0-unforcedValue k A B μ (qFactorPath k μ p0 T) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => unforcedValue_derivative k A B μ (qFactorPath k μ p0) (qFactorVel k μ p0 s) s
      (qFactorPath_degree k hk μ p0) (qFactorVel_degree k hk μ p0 s)
      (fun i => qFactorPath_deriv k hk μ hμ p0 i s)) (hrate.intervalIntegrable 0 T)
  have he : (fun s => longCost k A B (qFactorPath k μ p0 s) (qFactorVel k μ p0 s) (unforcedControl k (B/(A+B)) μ p0 s)) =
      fun s => -unforcedValueRate k A B μ (qFactorPath k μ p0 s) (qFactorVel k μ p0 s) := by
    funext s; linarith [calibrated_path_cost_identity k hk A B μ hA hB hμeq hμ p0 s]
  rw [he,intervalIntegral.integral_neg,hftc,qFactorPath_initial k μ p0 hp0]; ring

end RitzPk.Strip
