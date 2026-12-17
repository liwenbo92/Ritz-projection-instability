import RitzPk.Completion.Planar.MixedCenter
import RitzPk.Completion.Planar.BellmanTrajectory

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Polynomial
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ}

def weightedPolynomialMoment (mu : ℝ) (p : Polynomial ℝ) : ℝ :=
  ∫ r in (0:ℝ)..1, Real.rpow r mu*p.eval r

theorem weightedPolynomialMoment_add (mu : ℝ) (hmu : 0 ≤ mu) (p q : Polynomial ℝ) :
    weightedPolynomialMoment mu (p+q) =
      weightedPolynomialMoment mu p+weightedPolynomialMoment mu q := by
  unfold weightedPolynomialMoment
  simp only [Polynomial.eval_add,mul_add]
  exact intervalIntegral.integral_add
    (((Real.continuous_rpow_const hmu).mul p.continuous).intervalIntegrable 0 1)
    (((Real.continuous_rpow_const hmu).mul q.continuous).intervalIntegrable 0 1)

theorem weightedPolynomialMoment_C_mul (mu a : ℝ) (p : Polynomial ℝ) :
    weightedPolynomialMoment mu (C a*p) = a*weightedPolynomialMoment mu p := by
  unfold weightedPolynomialMoment
  simp only [Polynomial.eval_mul,Polynomial.eval_C]
  have he : (fun r : ℝ => Real.rpow r mu*(a*p.eval r)) =
      fun r => a*(Real.rpow r mu*p.eval r) := by funext r; ring
  rw [he,intervalIntegral.integral_const_mul]

theorem weightedPolynomialMoment_neg (mu : ℝ) (p : Polynomial ℝ) :
    weightedPolynomialMoment mu (-p) = -weightedPolynomialMoment mu p := by
  have he : -p=C (-1:ℝ)*p := by simp
  rw [he,weightedPolynomialMoment_C_mul]
  ring

/-- The r=0 endpoint is included; positive mu makes every displayed
power continuous there, including the constant polynomial mode. -/
theorem weighted_power_integral (mu : ℝ) (hmu : 0 < mu) (j : ℕ) :
    (∫ r in (0:ℝ)..1, Real.rpow r mu*r^j)=1/(mu+(j:ℝ)+1) := by
  have he : (∫ r in (0:ℝ)..1, Real.rpow r mu*r^j) =
      ∫ r in (0:ℝ)..1, Real.rpow r (mu+(j:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr0 : 0 ≤ r := (show r ∈ Icc (0:ℝ) 1 from by
      simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hr).1
    change r ^ mu * r ^ j = r ^ (mu + (j : ℝ))
    rw [Real.rpow_add_of_nonneg hr0 hmu.le (Nat.cast_nonneg j),Real.rpow_natCast]
  rw [he]
  change (∫ r in (0:ℝ)..1, r ^ (mu + (j : ℝ))) = _
  rw [integral_rpow (Or.inl (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)] : -1 < mu+(j:ℝ)))]
  simp only [Real.one_rpow,
    Real.zero_rpow (ne_of_gt (by positivity : 0 < mu+(j:ℝ)+1)),sub_zero]

theorem weightedPolynomialMoment_finitePoly (mu : ℝ) (hmu : 0 < mu)
    (n : ℕ) (a : ℕ → ℝ) :
    weightedPolynomialMoment mu (RitzPk.Strip.finitePoly n a) =
      ∑ j ∈ Finset.range n, a j/(mu+(j:ℝ)+1) := by
  have he : (fun r : ℝ => Real.rpow r mu*(RitzPk.Strip.finitePoly n a).eval r) =
      fun r => ∑ j ∈ Finset.range n, a j*(Real.rpow r mu*r^j) := by
    funext r
    simp only [RitzPk.Strip.finitePoly,Polynomial.eval_finset_sum,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  unfold weightedPolynomialMoment
  rw [he,intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const_mul,weighted_power_integral mu hmu j]
    ring
  · intro j hj
    exact (continuous_const.mul ((Real.continuous_rpow_const hmu.le).mul
      (continuous_id.pow j))).intervalIntegrable 0 1

/-- The full polynomial moment identity.  The proof retains all
coefficients and uses Mathlib's ordinary real-power integral. -/
theorem weightedPolynomialMoment_euler (mu : ℝ) (hmu : 0 < mu) (p : Polynomial ℝ) :
    weightedPolynomialMoment mu (C (mu+1)*p+X*derivative p)=p.eval 1 := by
  let n := p.natDegree+1
  have hp : p.natDegree<n := by dsimp [n]; omega
  have he : C (mu+1)*p+X*derivative p =
      RitzPk.Strip.finitePoly n (fun j => (mu+1+(j:ℝ))*p.coeff j) := by
    ext j
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,RitzPk.Strip.coeff_euler,
      RitzPk.Strip.finitePoly_coeff]
    by_cases hj : j<n
    · rw [if_pos hj]
      ring
    · rw [if_neg hj,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      ring
  calc
    _ = ∑ j ∈ Finset.range n, ((mu+1+(j:ℝ))*p.coeff j)/(mu+(j:ℝ)+1) := by
      rw [he,weightedPolynomialMoment_finitePoly mu hmu]
    _ = ∑ j ∈ Finset.range n, p.coeff j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hd : mu+(j:ℝ)+1 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hd]
      ring
    _ = p.eval 1 := by
      have h := congrArg (Polynomial.evalRingHom (1 : ℝ))
        (RitzPk.Strip.finitePoly_reconstruct n p hp)
      unfold RitzPk.Strip.finitePoly at h
      rw [map_sum] at h
      simpa using h

theorem weightedPolynomialMoment_resolvent (mu : ℝ) (hmu : 0 < mu)
    (p : Polynomial ℝ) :
    weightedPolynomialMoment mu (-(p+X*derivative p))-
      mu*weightedPolynomialMoment mu p = -p.eval 1 := by
  have h := weightedPolynomialMoment_euler mu hmu p
  have he : C (mu+1)*p+X*derivative p = (p+X*derivative p)+C mu*p := by
    rw [Polynomial.C_add,Polynomial.C_1]
    ring
  rw [he,weightedPolynomialMoment_add mu hmu.le,weightedPolynomialMoment_C_mul] at h
  rw [weightedPolynomialMoment_neg]
  linarith

def characteristicDerivativePolynomial (alpha : ℝ) (F : totalDegreeSpace 1 k) :
    Polynomial ℝ :=
  (derivative (linePolynomialOf F)).comp (C alpha*(1-X))

@[simp] theorem characteristicDerivativePolynomial_eval (F : totalDegreeSpace 1 k) (r : ℝ) :
    (characteristicDerivativePolynomial alpha F).eval r =
      lineValue (lineDerivative F) (alpha*(1-r)) := by
  simp only [characteristicDerivativePolynomial,Polynomial.eval_comp,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_one,
    Polynomial.eval_X,lineDerivative_value]

theorem characteristicDerivativePolynomial_transport (hk : 0 < k)
    (F : totalDegreeSpace 1 k) :
    characteristicDerivativePolynomial alpha (characteristicVelocity hk alpha F) =
      -(characteristicDerivativePolynomial alpha F+
        X*derivative (characteristicDerivativePolynomial alpha F)) := by
  simp only [characteristicDerivativePolynomial,linePolynomialOf_characteristic,
    Polynomial.derivative_neg,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_X,Polynomial.derivative_C,Polynomial.derivative_one,
    Polynomial.derivative_comp,Polynomial.neg_comp,Polynomial.sub_comp,
    Polynomial.add_comp,Polynomial.mul_comp,Polynomial.X_comp,Polynomial.C_comp,
    Polynomial.one_comp,Polynomial.zero_comp]
  ring

theorem mixedFunctional_eq_weightedMoment (F : totalDegreeSpace 1 k) :
    mixedFunctional alpha F =
      ((5/3:ℝ)*alpha/(endpointDimension k*endpointRate alpha))*
        weightedPolynomialMoment (endpointRate alpha) (characteristicDerivativePolynomial alpha F) := by
  simp only [mixedFunctional,weightedPolynomialMoment,characteristicDerivativePolynomial_eval]

theorem mixedFunctional_add (ha' : alpha < 2/3) (F G : totalDegreeSpace 1 k) :
    mixedFunctional alpha (F+G)=mixedFunctional alpha F+mixedFunctional alpha G := by
  have harg : Continuous (fun r : ℝ => alpha*(1-r)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have hint (Q : totalDegreeSpace 1 k) : IntervalIntegrable
      (fun r : ℝ => Real.rpow r (endpointRate alpha)*
        lineValue (lineDerivative Q) (alpha*(1-r))) volume 0 1 :=
    ((Real.continuous_rpow_const (endpointRate_pos ha').le).mul
      ((lineValue_continuous (lineDerivative Q)).comp harg)).intervalIntegrable 0 1
  have hD : lineDerivative (F+G)=lineDerivative F+lineDerivative G :=
    (lineDerivativeLinear k).map_add F G
  unfold mixedFunctional
  rw [hD]
  change _*(∫ r in (0:ℝ)..1, Real.rpow r (endpointRate alpha)*
    (lineValue (lineDerivative F) (alpha*(1-r))+
      lineValue (lineDerivative G) (alpha*(1-r)))) = _
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (hint F) (hint G)]
  ring

theorem mixedFunctional_smul (a : ℝ) (F : totalDegreeSpace 1 k) :
    mixedFunctional alpha (a • F)=a*mixedFunctional alpha F := by
  have hD : lineDerivative (a • F)=a • lineDerivative F :=
    (lineDerivativeLinear k).map_smul a F
  unfold mixedFunctional
  rw [hD]
  have he : (fun r : ℝ => Real.rpow r (endpointRate alpha)*
      lineValue (a • lineDerivative F) (alpha*(1-r))) =
      fun r => a*(Real.rpow r (endpointRate alpha)*
        lineValue (lineDerivative F) (alpha*(1-r))) := by
    funext r
    change _*(a*lineValue (lineDerivative F) (alpha*(1-r))) = _
    ring
  rw [he,intervalIntegral.integral_const_mul]
  ring

def mixedLinear (alpha : ℝ) (ha' : alpha < 2/3) :
    totalDegreeSpace 1 k →ₗ[ℝ] ℝ where
  toFun := mixedFunctional alpha
  map_add' := mixedFunctional_add ha'
  map_smul' a F := mixedFunctional_smul a F

theorem endpointRate_sq (ha' : alpha < 2/3) :
    endpointRate alpha^2=1-3*alpha/2 :=
  Real.sq_sqrt (by linarith)

theorem planarB_endpointRate_sq (ha' : alpha < 2/3) :
    planarB alpha*endpointRate alpha^2=(5/3:ℝ) := by
  rw [endpointRate_sq ha']
  unfold planarB
  have hd : (2/3:ℝ)-alpha ≠ 0 := by linarith
  rw [div_mul_eq_mul_div,div_eq_iff (mul_ne_zero (by norm_num) hd)]
  ring

/-- The exact original integral I, for every full characteristic datum.
No spectrum, diagonalization, or trajectory is needed for this identity. -/
theorem mixedFunctional_resolvent (hk : 0 < k) (ha' : alpha < 2/3)
    (F : totalDegreeSpace 1 k) :
    mixedFunctional alpha (characteristicVelocity hk alpha F)-
      endpointRate alpha*mixedFunctional alpha F =
        -(planarB alpha*endpointRate alpha/endpointDimension k)*
          (alpha*lineValue (lineDerivative F) 0) := by
  let p := characteristicDerivativePolynomial alpha F
  have h := weightedPolynomialMoment_resolvent (endpointRate alpha)
    (endpointRate_pos ha') p
  have he : p.eval 1=lineValue (lineDerivative F) 0 := by
    simpa only [p,characteristicDerivativePolynomial_eval,sub_self,mul_zero] using
      characteristicDerivativePolynomial_eval (alpha := alpha) F (1:ℝ)
  rw [he] at h
  rw [mixedFunctional_eq_weightedMoment,mixedFunctional_eq_weightedMoment,
    characteristicDerivativePolynomial_transport hk]
  have hscale : ((5/3:ℝ)*alpha/(endpointDimension k*endpointRate alpha)) =
      (planarB alpha*endpointRate alpha/endpointDimension k)*alpha := by
    rw [← planarB_endpointRate_sq ha']
    field_simp [(endpointDimension_pos hk).ne',(endpointRate_pos ha').ne']
  rw [hscale]
  dsimp [p] at h
  nlinarith [congrArg (fun z : ℝ =>
    ((planarB alpha*endpointRate alpha/endpointDimension k)*alpha)*z) h]

def mixedStateLinear (alpha : ℝ) (ha' : alpha < 2/3) :
    Module.Dual ℝ (PlanarState k alpha) :=
  (mixedLinear alpha ha').comp (stateBlockLinear k alpha 0)

theorem stateLinear_hasDerivAt (L : Module.Dual ℝ (PlanarState k alpha))
    (x : ℝ → PlanarState k alpha) (v : PlanarState k alpha) (s : ℝ)
    (hx : ∀ block a, HasDerivAt (fun t => stateCoefficient (x t) block a)
      (stateCoefficient v block a) s) :
    HasDerivAt (fun t => L (x t)) (L v) s := by
  have he : (fun t => L (x t)) = fun t => ∑ i : StateCoefficientIndex k,
      stateCoefficient (x t) i.1 i.2*L (stateCoefficientGenerator k alpha i) := by
    funext t
    exact stateLinear_expand L (x t)
  rw [he,stateLinear_expand L v]
  apply HasDerivAt.fun_sum
  intro i hi
  exact (hx i.1 i.2).mul_const _

theorem stateLinear_tendsto_zero (L : Module.Dual ℝ (PlanarState k alpha))
    (x : ℝ → PlanarState k alpha)
    (hx : ∀ block a, Tendsto (fun t => stateCoefficient (x t) block a) atTop (𝓝 0)) :
    Tendsto (fun t => L (x t)) atTop (𝓝 0) := by
  have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
    (hx i.1 i.2).mul_const (L (stateCoefficientGenerator k alpha i)))
  simpa only [← stateLinear_expand,zero_mul,Finset.sum_const_zero] using hsum

namespace FullTrajectory
variable (hk : 0 < k) (ha' : alpha < 2/3) (Y : FullTrajectory (alpha := alpha) hk)

include ha' in
/-- Multiplication by the actual stable endpoint exponential converts
the resolvent identity into the full forcing term in (6.6). -/
theorem mixed_forcing_storage_hasDerivAt (x0 s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt
      (fun t => x0*RitzPk.Strip.decMode (endpointRate alpha) t*
        mixedFunctional alpha (Y.state t).1.val)
      (-(planarB alpha*endpointRate alpha/endpointDimension k)*
        (x0*RitzPk.Strip.decMode (endpointRate alpha) s)*
          (alpha*lineValue (lineDerivative (Y.state s).1.val) 0)) s := by
  have hI := stateLinear_hasDerivAt (mixedStateLinear alpha ha') Y.state
    (Y.velocity s) s (Y.derivative s hs)
  change HasDerivAt (fun t => mixedFunctional alpha (Y.state t).1.val)
    (mixedFunctional alpha (Y.velocity s).1.val) s at hI
  have h := ((RitzPk.Strip.decMode_deriv (endpointRate alpha) s).const_mul x0).mul hI
  have hrow := mixedFunctional_resolvent hk ha' (Y.state s).1.val
  rw [← Y.legal s hs] at hrow
  convert h using 1 <;> try rfl
  nlinarith [congrArg (fun z : ℝ =>
    (x0*RitzPk.Strip.decMode (endpointRate alpha) s)*z) hrow]

include ha' in
theorem mixed_forcing_storage_tendsto_zero (x0 : ℝ) :
    Tendsto (fun s => x0*RitzPk.Strip.decMode (endpointRate alpha) s*
      mixedFunctional alpha (Y.state s).1.val) atTop (𝓝 0) := by
  have hI := stateLinear_tendsto_zero (mixedStateLinear alpha ha') Y.state
    (Y.coefficient_tendsto_zero hk)
  change Tendsto (fun s => mixedFunctional alpha (Y.state s).1.val) atTop (𝓝 0) at hI
  have hx := (RitzPk.Strip.decMode_tendsto_zero (endpointRate alpha)
    (endpointRate_pos ha')).const_mul x0
  simpa only [zero_mul,mul_zero] using hx.mul hI

end FullTrajectory
end RitzPk.Completion.Planar
