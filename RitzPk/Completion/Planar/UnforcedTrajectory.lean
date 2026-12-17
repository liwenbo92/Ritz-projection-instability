import RitzPk.Completion.Planar.UnforcedTrajectoryBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

def unforcedState (hk : 0 < k) (theta mu : ℝ) (p0 c0 : Polynomial ℝ)
    (s : ℝ) : PlanarState k alpha :=
  (0,
    ⟨lineOfPolynomial (RitzPk.Strip.anchored (RitzPk.Strip.qFactorPath k mu p0 s))
      (RitzPk.Strip.anchored_degree k _ (RitzPk.Strip.qFactorPath_degree k hk mu p0 s)),
      by change (RitzPk.Strip.anchored (RitzPk.Strip.qFactorPath k mu p0 s)).eval 1 = 0
         simp [RitzPk.Strip.anchored]⟩,
    ⟨lineOfPolynomial (RitzPk.Strip.commonPath k theta mu p0 c0 s)
      (RitzPk.Strip.commonPath_degree k theta mu p0 c0 s),
      RitzPk.Strip.commonPath_anchor k theta mu p0 c0 s⟩,
    0)

def unforcedVelocity (hk : 0 < k) (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (s : ℝ) : PlanarState k alpha :=
  (0,
    ⟨lineOfPolynomial (RitzPk.Strip.anchored (RitzPk.Strip.qFactorVel k mu p0 s))
      (RitzPk.Strip.anchored_degree k _ (RitzPk.Strip.qFactorVel_degree k hk mu p0 s)),
      by change (RitzPk.Strip.anchored (RitzPk.Strip.qFactorVel k mu p0 s)).eval 1 = 0
         simp [RitzPk.Strip.anchored]⟩,
    ⟨lineOfPolynomial (RitzPk.Strip.commonVel k theta mu p0 c0 s)
      (commonVel_degree hk theta mu p0 c0 s),
      commonVel_anchor hk theta mu hmu p0 c0 s⟩,
    0)

theorem unforcedState_coefficient (hk : 0 < k) (theta mu : ℝ)
    (p0 c0 : Polynomial ℝ) (s : ℝ) (block : Fin 4) (a : Exponent 1 k) :
    stateCoefficient (unforcedState (alpha := alpha) hk theta mu p0 c0 s) block a =
      ![0,(RitzPk.Strip.anchored (RitzPk.Strip.qFactorPath k mu p0 s)).coeff (exponent a 0),
        (RitzPk.Strip.commonPath k theta mu p0 c0 s).coeff (exponent a 0),0] block := by
  fin_cases block <;> simp [unforcedState,stateCoefficient,lineOfPolynomial_coefficient]

theorem unforcedVelocity_coefficient (hk : 0 < k) (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (s : ℝ) (block : Fin 4) (a : Exponent 1 k) :
    stateCoefficient (unforcedVelocity (alpha := alpha) hk theta mu hmu p0 c0 s) block a =
      ![0,(RitzPk.Strip.anchored (RitzPk.Strip.qFactorVel k mu p0 s)).coeff (exponent a 0),
        (RitzPk.Strip.commonVel k theta mu p0 c0 s).coeff (exponent a 0),0] block := by
  fin_cases block <;> simp [unforcedVelocity,stateCoefficient,lineOfPolynomial_coefficient]

theorem unforcedState_hasDerivAt (hk : 0 < k) (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (s : ℝ) (block : Fin 4) (a : Exponent 1 k) :
    HasDerivAt (fun r => stateCoefficient
      (unforcedState (alpha := alpha) hk theta mu p0 c0 r) block a)
      (stateCoefficient (unforcedVelocity (alpha := alpha) hk theta mu hmu p0 c0 s) block a) s := by
  fin_cases block
  · simpa [unforcedState_coefficient,unforcedVelocity_coefficient] using
      hasDerivAt_const s (0:ℝ)
  · simpa [unforcedState_coefficient,unforcedVelocity_coefficient] using
      anchored_coeff_hasDerivAt (RitzPk.Strip.qFactorPath k mu p0)
        (RitzPk.Strip.qFactorVel k mu p0) s
        (fun j => RitzPk.Strip.qFactorPath_deriv k hk mu hmu p0 j s) (exponent a 0)
  · simpa [unforcedState_coefficient,unforcedVelocity_coefficient] using
      RitzPk.Strip.commonPath_deriv k hk theta mu hmu p0 c0 (exponent a 0) s
  · simpa [unforcedState_coefficient,unforcedVelocity_coefficient] using
      hasDerivAt_const s (0:ℝ)

theorem unforcedState_coefficient_continuous (hk : 0 < k) (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (block : Fin 4) (a : Exponent 1 k) :
    Continuous (fun s => stateCoefficient
      (unforcedState (alpha := alpha) hk theta mu p0 c0 s) block a) :=
  continuous_iff_continuousAt.mpr (fun s =>
    (unforcedState_hasDerivAt hk theta mu hmu p0 c0 s block a).continuousAt)

theorem unforcedVelocity_coefficient_continuous (hk : 0 < k) (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (block : Fin 4) (a : Exponent 1 k) :
    Continuous (fun s => stateCoefficient
      (unforcedVelocity (alpha := alpha) hk theta mu hmu p0 c0 s) block a) := by
  fin_cases block
  · simpa [unforcedVelocity_coefficient] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  · simpa [unforcedVelocity_coefficient] using
      anchored_coeff_continuous (RitzPk.Strip.qFactorVel k mu p0)
        (RitzPk.Strip.qVel_cont_coeff k hk mu hmu p0) (exponent a 0)
  · simpa [unforcedVelocity_coefficient] using
      commonVel_coefficient_continuous hk theta mu hmu p0 c0 (exponent a 0)
  · simpa [unforcedVelocity_coefficient] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))

theorem unforcedState_coefficient_envelope (hk : 0 < k) (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (block : Fin 4) (a : Exponent 1 k) :
    ScalarExpEnvelope mu (fun s => stateCoefficient
      (unforcedState (alpha := alpha) hk theta mu p0 c0 s) block a) := by
  fin_cases block
  · simpa [unforcedState_coefficient] using ScalarExpEnvelope.zero mu
  · simpa [unforcedState_coefficient] using
      anchored_coefficient_envelope (RitzPk.Strip.qFactorPath k mu p0)
        (qFactorPath_coefficient_envelope (k := k) mu hmu p0) (exponent a 0)
  · simpa [unforcedState_coefficient] using
      commonPath_coefficient_envelope (k := k) theta mu hmu p0 c0 (exponent a 0)
  · simpa [unforcedState_coefficient] using ScalarExpEnvelope.zero mu

theorem unforcedVelocity_coefficient_envelope (hk : 0 < k) (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (block : Fin 4) (a : Exponent 1 k) :
    ScalarExpEnvelope mu (fun s => stateCoefficient
      (unforcedVelocity (alpha := alpha) hk theta mu hmu p0 c0 s) block a) := by
  fin_cases block
  · simpa [unforcedVelocity_coefficient] using ScalarExpEnvelope.zero mu
  · simpa [unforcedVelocity_coefficient] using
      anchored_coefficient_envelope (RitzPk.Strip.qFactorVel k mu p0)
        (qFactorVel_coefficient_envelope (k := k) mu hmu p0) (exponent a 0)
  · simpa [unforcedVelocity_coefficient] using
      commonVel_coefficient_envelope (k := k) theta mu hmu p0 c0 (exponent a 0)
  · simpa [unforcedVelocity_coefficient] using ScalarExpEnvelope.zero mu

/-- Both full q,c vectors and both full velocity vectors share the same
positive mode rate.  Their finite coefficient constants are summed. -/
theorem unforced_exponential (hk : 0 < k) (theta mu : ℝ) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (p0 c0 : Polynomial ℝ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s, 0 ≤ s →
      stateSq (unforcedState (alpha := alpha) hk theta mu p0 c0 s)+
        stateSq (unforcedVelocity (alpha := alpha) hk theta mu hmu1 p0 c0 s) ≤ C^2*Real.exp (-2*c*s) := by
  obtain ⟨Dq,hDq,hq⟩ := lineOfPolynomial_square_envelope
    (fun s => RitzPk.Strip.anchored (RitzPk.Strip.qFactorPath k mu p0 s))
    (fun s => RitzPk.Strip.anchored_degree k _ (RitzPk.Strip.qFactorPath_degree k hk mu p0 s))
    (anchored_coefficient_envelope _ (qFactorPath_coefficient_envelope (k := k) mu hmu1 p0))
  obtain ⟨Dc,hDc,hc⟩ := lineOfPolynomial_square_envelope
    (RitzPk.Strip.commonPath k theta mu p0 c0)
    (RitzPk.Strip.commonPath_degree k theta mu p0 c0)
    (commonPath_coefficient_envelope (k := k) theta mu hmu1 p0 c0)
  obtain ⟨Dqv,hDqv,hqv⟩ := lineOfPolynomial_square_envelope
    (fun s => RitzPk.Strip.anchored (RitzPk.Strip.qFactorVel k mu p0 s))
    (fun s => RitzPk.Strip.anchored_degree k _ (RitzPk.Strip.qFactorVel_degree k hk mu p0 s))
    (anchored_coefficient_envelope _ (qFactorVel_coefficient_envelope (k := k) mu hmu1 p0))
  obtain ⟨Dcv,hDcv,hcv⟩ := lineOfPolynomial_square_envelope
    (RitzPk.Strip.commonVel k theta mu p0 c0) (commonVel_degree hk theta mu p0 c0)
    (commonVel_coefficient_envelope (k := k) theta mu hmu1 p0 c0)
  let D := (Dq+Dc)+(Dqv+Dcv)
  have hD : 0 ≤ D := add_nonneg (add_nonneg hDq hDc) (add_nonneg hDqv hDcv)
  refine ⟨Real.sqrt D+1,mu,by positivity,hmu0,?_⟩
  intro s hs
  have htotal : stateSq (unforcedState (alpha := alpha) hk theta mu p0 c0 s)+
      stateSq (unforcedVelocity (alpha := alpha) hk theta mu hmu1 p0 c0 s) ≤ D*Real.exp (-2*mu*s) := by
    dsimp [D]
    simpa only [unforcedState,unforcedVelocity,stateSq,Submodule.coe_zero,coefficientSq_zero,
      zero_add,add_zero,add_mul] using
      add_le_add (add_le_add (hq s hs) (hc s hs)) (add_le_add (hqv s hs) (hcv s hs))
  apply htotal.trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith [Real.sq_sqrt hD,Real.sqrt_nonneg D]

theorem unforced_runningCost_integrable (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (p0 c0 : Polynomial ℝ) :
    IntegrableOn (fun s => runningCost hk
      (unforcedState (alpha := alpha) hk theta mu p0 c0 s)
      (unforcedVelocity (alpha := alpha) hk theta mu hmu1 p0 c0 s)) (Ici (0:ℝ)) := by
  simpa only [fullRunningAction_diagonal] using
    fullPairAction_integrable_of_scalar_envelopes (fullRunningAction hk alpha)
      (unforcedState (alpha := alpha) hk theta mu p0 c0) (unforcedVelocity (alpha := alpha) hk theta mu hmu1 p0 c0) hmu0
      (unforcedState_coefficient_continuous hk theta mu hmu1 p0 c0)
      (unforcedVelocity_coefficient_continuous hk theta mu hmu1 p0 c0)
      (unforcedState_coefficient_envelope hk theta mu hmu1 p0 c0)
      (unforcedVelocity_coefficient_envelope hk theta mu hmu1 p0 c0)

/-- Concrete full legal path; every original field is proved above. -/
def unforcedTrajectoryFromFactor (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (p0 c0 : Polynomial ℝ) :
    FullTrajectory (alpha := alpha) hk where
  state := unforcedState (alpha := alpha) hk theta mu p0 c0
  velocity := unforcedVelocity (alpha := alpha) hk theta mu hmu1 p0 c0
  legal s hs := by
    change (0 : totalDegreeSpace 1 k) = characteristicVelocity hk alpha 0
    simp [characteristicVelocity]
  derivative s hs := unforcedState_hasDerivAt hk theta mu hmu1 p0 c0 s
  velocity_continuous block a :=
    (unforcedVelocity_coefficient_continuous hk theta mu hmu1 p0 c0 block a).continuousOn
  exponential := unforced_exponential hk theta mu hmu0 hmu1 p0 c0
  integrable := unforced_runningCost_integrable hk theta mu hmu0 hmu1 p0 c0

/-- No factorization or decay assumption is supplied for q0 or c0.
Their existing anchored-space membership is the whole input. -/
def unforcedTrajectory (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) :
    FullTrajectory (alpha := alpha) hk :=
  unforcedTrajectoryFromFactor (alpha := alpha) hk theta mu hmu0 hmu1
    (lineAnchorFactor hk q0) (linePolynomialOf c0.val)

@[simp] theorem unforcedTrajectory_initial (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) :
    (unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).state 0 =
      (0,q0,c0,0) := by
  refine Prod.ext rfl ?_
  apply Prod.ext
  · apply Subtype.ext
    apply linePolynomialOf_injective
    change linePolynomialOf (lineOfPolynomial
      (RitzPk.Strip.anchored (RitzPk.Strip.qFactorPath k mu (lineAnchorFactor hk q0) 0))
        (RitzPk.Strip.anchored_degree k _ (RitzPk.Strip.qFactorPath_degree k hk mu (lineAnchorFactor hk q0) 0))) =
        linePolynomialOf q0.val
    rw [linePolynomialOf_lineOfPolynomial,
      RitzPk.Strip.qFactorPath_initial k mu _ (lineAnchorFactor_degree hk q0),
      lineAnchorFactor_identity]
  · apply Prod.ext
    · apply Subtype.ext
      apply linePolynomialOf_injective
      change linePolynomialOf (lineOfPolynomial
        (RitzPk.Strip.commonPath k theta mu (lineAnchorFactor hk q0) (linePolynomialOf c0.val) 0)
        (RitzPk.Strip.commonPath_degree k theta mu (lineAnchorFactor hk q0) (linePolynomialOf c0.val) 0)) =
          linePolynomialOf c0.val
      have hc0 : (linePolynomialOf c0.val).eval 0 = 0 := by
        rw [linePolynomialOf_eval]
        exact c0.property
      rw [linePolynomialOf_lineOfPolynomial,RitzPk.Strip.commonPath_initial k theta mu
        _ _ (linePolynomialOf_degree c0.val) hc0]
    · rfl

theorem unforcedTrajectory_q_polynomial (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    linePolynomialOf ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).state s).2.1.val =
      RitzPk.Strip.anchored (RitzPk.Strip.qFactorPath k mu (lineAnchorFactor hk q0) s) :=
  linePolynomialOf_lineOfPolynomial _
    (RitzPk.Strip.anchored_degree k _ (RitzPk.Strip.qFactorPath_degree k hk mu (lineAnchorFactor hk q0) s))

theorem unforcedTrajectory_qVelocity_polynomial (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    linePolynomialOf ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).velocity s).2.1.val =
      RitzPk.Strip.anchored (RitzPk.Strip.qFactorVel k mu (lineAnchorFactor hk q0) s) :=
  linePolynomialOf_lineOfPolynomial _
    (RitzPk.Strip.anchored_degree k _ (RitzPk.Strip.qFactorVel_degree k hk mu (lineAnchorFactor hk q0) s))

theorem unforcedTrajectory_c_polynomial (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    linePolynomialOf ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).state s).2.2.1.val =
      RitzPk.Strip.commonPath k theta mu (lineAnchorFactor hk q0) (linePolynomialOf c0.val) s :=
  linePolynomialOf_lineOfPolynomial _
    (RitzPk.Strip.commonPath_degree k theta mu (lineAnchorFactor hk q0) (linePolynomialOf c0.val) s)

theorem unforcedTrajectory_cVelocity_polynomial (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    linePolynomialOf ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).velocity s).2.2.1.val =
      RitzPk.Strip.commonVel k theta mu (lineAnchorFactor hk q0) (linePolynomialOf c0.val) s :=
  linePolynomialOf_lineOfPolynomial _
    (commonVel_degree hk theta mu (lineAnchorFactor hk q0) (linePolynomialOf c0.val) s)

@[simp] theorem unforcedTrajectory_F (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).state s).1 = 0 := rfl

@[simp] theorem unforcedTrajectory_H (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).state s).2.2.2 = 0 := rfl

@[simp] theorem unforcedTrajectory_velocity_F (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).velocity s).1 = 0 := rfl

@[simp] theorem unforcedTrajectory_velocity_H (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).velocity s).2.2.2 = 0 := rfl

theorem unforcedTrajectory_endpoint (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    lineValue ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).state s).2.1.val 0 =
      lineValue q0.val 0*RitzPk.Strip.decMode mu s := by
  rw [← linePolynomialOf_eval,unforcedTrajectory_q_polynomial]
  simp only [RitzPk.Strip.anchored,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_X,sub_zero,one_mul]
  rw [RitzPk.Strip.qFactorPath_endpoint k hk mu hmu1]
  simp only [RitzPk.Strip.endpointPath,lineAnchorFactor_endpoint]

theorem unforcedTrajectory_endpoint_velocity (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    lineValue ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).velocity s).2.1.val 0 =
      -mu*(lineValue q0.val 0*RitzPk.Strip.decMode mu s) := by
  rw [← linePolynomialOf_eval,unforcedTrajectory_qVelocity_polynomial]
  simp only [RitzPk.Strip.anchored,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_X,sub_zero,one_mul]
  rw [RitzPk.Strip.qFactorVel_endpoint k hk mu hmu1]
  simp only [RitzPk.Strip.endpointPath,lineAnchorFactor_endpoint]

/-- The actual c velocity plus its Euler term is precisely the
recovered degree-k common control, with its genuine top coefficient. -/
theorem unforcedTrajectory_longG_polynomial (hk : 0 < k) (theta mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) (q0 : lineAnchor k 1) (c0 : lineAnchor k 0) (s : ℝ) :
    linePolynomialOf (longG hk
      ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).state s)
      ((unforcedTrajectory (alpha := alpha) hk theta mu hmu0 hmu1 q0 c0).velocity s)) =
      RitzPk.Strip.unforcedControl k theta mu (lineAnchorFactor hk q0) s := by
  have hz : lineConstant k (alpha*lineValue (lineDerivative (0 : totalDegreeSpace 1 k)) 0) = 0 := by
    rw [lineDerivative_zero,show lineValue (0 : totalDegreeSpace 1 k) 0 = 0 by rfl,mul_zero]
    rfl
  unfold longG
  rw [unforcedTrajectory_F,Submodule.coe_zero,hz,add_zero,linePolynomialOf_add,
    linePolynomialOf_euler,unforcedTrajectory_cVelocity_polynomial,unforcedTrajectory_c_polynomial]
  exact RitzPk.Strip.commonVel_equation k theta mu
    (lineAnchorFactor hk q0) (linePolynomialOf c0.val) s

end RitzPk.Completion.Planar
