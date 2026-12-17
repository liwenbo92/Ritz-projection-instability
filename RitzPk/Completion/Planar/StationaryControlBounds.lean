import RitzPk.Completion.Planar.RetainedSharpUpper
import RitzPk.Completion.Planar.SourceMidpointUniform
import RitzPk.Completion.Planar.StationaryEnergyCancellation
import RitzPk.Completion.Planar.RawVelocityControl

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- All four full root traces are bounded in the inherited state norm.
The inverse short-block scale is fixed before any physical model. -/
theorem normalizedRootTrace_stateSq_bound (hk : 0 < k) (u : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : PlanarState k alpha,
      (∑ e : Fin 4, coefficientSq (literalCollarTrace hk (shortScaleInv u x) e)) ≤
        C*stateSq x := by
  let A : RealAction (PlanarState k alpha) := ∑ e : Fin 4,
    pullAction (trialLineCoefficientAction k)
      ((literalCollarTraceLinear hk alpha e).comp (shortScaleInv u))
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := PlanarState k alpha) (trialStateCoefficientAction k alpha) A
    trialStateCoefficientAction_symmetric trialStateCoefficientAction_positive
  refine ⟨C,hC,fun x => ?_⟩
  simpa only [A,LinearMap.sum_apply,pullAction_apply,LinearMap.comp_apply,
    literalCollarTraceLinear_apply,trialLineCoefficientAction_diagonal,
    trialStateCoefficientAction_diagonal] using hbound x

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

theorem retainedRootTrace_normalizedRoot (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U=R.normalizedRoot hk x) (e : Fin 4) :
    R.retainedRootTrace hk U e=literalCollarTrace hk (shortScaleInv p.u x) e := by
  unfold retainedRootTrace
  rw [hU]
  change literalCollarTrace hk ((physicalCoordinates R hk).equiv
    ((physicalCoordinates R hk).equiv.symm (shortScaleInv p.u x))) e=_
  rw [LinearEquiv.apply_symm_apply]

theorem normalizedCentralVelocity_denormalized (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k) :
    shortScaleInv p.u (R.normalizedCentralVelocity hk x U)=
      p.epsilon⁻¹ • ((physicalCoordinates R hk).equiv
        ((R.response k hk).child (R.childIndex 0) U)-shortScaleInv p.u x) := by
  unfold normalizedCentralVelocity
  have hsub (y : PlanarState k alpha) : shortScaleInv p.u (y-x) =
      shortScaleInv p.u y-shortScaleInv p.u x :=
    LinearMap.map_sub (M := PlanarState k alpha) (M₂ := PlanarState k alpha)
      (σ := RingHom.id ℝ) (shortScaleInv p.u) y x
  rw [map_smul,hsub,
    (shortScale_inverse p.u R.positive.u_pos
      ((physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 0) U))).2]

/-- The common raw child value is retained as its own scalar. This is
an identity on every complete root-fibre field, before minimization. -/
theorem retainedRawCentralVelocity_normalized (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U=R.normalizedRoot hk x) (e : Fin 4) :
    R.retainedRawCentralVelocity hk U e=
      rawVelocityEdgeLinear hk alpha p.u e
        (R.normalizedCentralVelocity hk x U,
          p.epsilon⁻¹*R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U
            R.traceGeometry.anchor) := by
  let T := literalCollarPolynomialLinear k e
  let P := physicalTrialEdgeTraceLinear hk alpha e
  let K := lineConstantLinear k
  let z := (physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 0) U)
  let a := R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U R.traceGeometry.anchor
  unfold retainedRawCentralVelocity
  rw [R.retainedRootTrace_normalizedRoot hk x U hU e]
  change p.epsilon⁻¹ • (T (P z+K a)-T (P (shortScaleInv p.u x)))=
    T (P (shortScaleInv p.u (R.normalizedCentralVelocity hk x U))+K (p.epsilon⁻¹*a))
  rw [R.normalizedCentralVelocity_denormalized hk x U]
  change p.epsilon⁻¹ • (T (P z+K a)-T (P (shortScaleInv p.u x)))=
    T (P (p.epsilon⁻¹ • (z-shortScaleInv p.u x))+K (p.epsilon⁻¹ • a))
  have hsub : P (z-shortScaleInv p.u x) = P z-P (shortScaleInv p.u x) :=
    LinearMap.map_sub (M := PlanarState k alpha) (M₂ := totalDegreeSpace 1 k)
      (σ := RingHom.id ℝ) P z (shortScaleInv p.u x)
  rw [map_smul P,hsub]
  simp only [map_smul,map_add,map_sub,smul_add,smul_sub]
  abel

/-- An actual bare-energy comparison, independent of its minimizer. -/
theorem retained_normalized_le_bare (U : R.geometry.Gauge R.traceGeometry k) :
    R.receiverRetainedEnergy U/p.epsilon ≤
      p.u⁻¹*((p.u/p.epsilon)*(R.response k hk).bare U U) := by
  have hret : R.receiverRetainedEnergy U ≤ (R.response k hk).bare U U := by
    rw [R.bare_receiver_split hk]
    exact le_add_of_nonneg_right (matchedEnergy_self_nonneg (R.receiverRestriction k U))
  calc
    _ ≤ (R.response k hk).bare U U/p.epsilon :=
      div_le_div_of_nonneg_right hret R.positive.epsilon_pos.le
    _ = _ := by field_simp [R.positive.u_pos.ne',R.positive.epsilon_pos.ne'] <;> ring

end PhysicalModel

/-- The actual full central velocity is controlled on every root fibre.
The constants and width threshold precede every later parameter tuple
with the same u and eta, every physical model and every full field. -/
theorem normalizedCentralVelocity_uniform_bound (hk : 0 < k) (hp : Positive alpha p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (q : Parameters), q.u=p.u → q.eta=p.eta →
      ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
      ∀ (x : PlanarState k alpha) (U : R.geometry.Gauge R.traceGeometry k),
        (R.response k hk).root U=R.normalizedRoot hk x →
        stateSq (R.normalizedCentralVelocity hk x U) ≤
          A*((q.u/q.epsilon)*(R.response k hk).bare U U+stateSq x) := by
  obtain ⟨Craw,hCraw,hraw⟩ := rawVelocity_stateSq_bound (alpha := alpha) hk hp.u_pos
  obtain ⟨Ctop,hCtop,htop⟩ := retainedRawVelocity_midpoint_coefficient_bound k
  obtain ⟨Cgeom,hCgeom,delta,hd,hd6,hgeom⟩ :=
    sourceMidpoint_physical_uniform_coefficients hk hp
  obtain ⟨Croot,hCroot,hroot⟩ := normalizedRootTrace_stateSq_bound (alpha := alpha) hk p.u
  let C : ℝ := Craw*Ctop*Cgeom
  have hC0 : 0 ≤ C := mul_nonneg
    (mul_nonneg (le_trans zero_le_one hCraw) (le_trans zero_le_one hCtop))
    (le_trans zero_le_one hCgeom)
  refine ⟨max 1 (C*(p.u⁻¹+Croot)),le_max_left _ _,delta,hd,hd6,?_⟩
  intro q hu heta R he x U hU
  let E : ℝ := (q.u/q.epsilon)*(R.response k hk).bare U U
  let X : ℝ := stateSq x
  let W : ℝ := ∑ e : Fin 4, ∑ j : Fin 4, ∑ a : Exponent 2 k,
    ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U e).cell j) a)^2
  let Q : ℝ := ∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk U e)
  have hE0 : 0 ≤ E := mul_nonneg
    (div_nonneg R.positive.u_pos.le R.positive.epsilon_pos.le)
    (actionPositive_psd (R.response k hk).bare (R.response k hk).barePos U)
  have hX0 : 0 ≤ X := stateSq_nonneg x
  have hroots : Q ≤ Croot*X := by
    simpa only [Q,X,R.retainedRootTrace_normalizedRoot hk x U hU,hu] using hroot x
  have hfields : W ≤ Cgeom*(R.receiverRetainedEnergy U/q.epsilon+Q) := by
    have hdom : W ≤ ∑ e : Fin 4, (coefficientSq (R.retainedRootTrace hk U e)+
        ∑ j : Fin 4, ∑ a : Exponent 2 k,
          ((polynomialEvalEquiv 2 k).symm ((R.sourceMidpointField hk U e).cell j) a)^2) := by
      apply Finset.sum_le_sum
      intro e heU
      exact le_add_of_nonneg_left (coefficientSq_nonneg _)
    exact hdom.trans (hgeom q hu heta R he U)
  have htrace : stateSq (R.normalizedCentralVelocity hk x U) ≤
      Craw*(∑ e : Fin 4, coefficientSq (R.retainedRawCentralVelocity hk U e)) := by
    have h := hraw (R.normalizedCentralVelocity hk x U)
      (q.epsilon⁻¹*R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U R.traceGeometry.anchor)
    simpa only [← hu,← R.retainedRawCentralVelocity_normalized hk x U hU] using h
  have hret : R.receiverRetainedEnergy U/q.epsilon ≤ p.u⁻¹*E := by
    simpa only [E,hu] using R.retained_normalized_le_bare hk U
  have htotal : R.receiverRetainedEnergy U/q.epsilon+Q ≤
      (p.u⁻¹+Croot)*(E+X) := by
    have hu0 : 0 ≤ p.u⁻¹ := inv_nonneg.mpr hp.u_pos.le
    have hr0 : 0 ≤ Croot := le_trans zero_le_one hCroot
    nlinarith [mul_nonneg hu0 hX0,mul_nonneg hr0 hE0]
  calc
    _ ≤ Craw*(∑ e : Fin 4, coefficientSq (R.retainedRawCentralVelocity hk U e)) := htrace
    _ ≤ Craw*(Ctop*W) := mul_le_mul_of_nonneg_left (htop alpha q R hk U)
      (le_trans zero_le_one hCraw)
    _ ≤ Craw*(Ctop*(Cgeom*(R.receiverRetainedEnergy U/q.epsilon+Q))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hfields (le_trans zero_le_one hCtop))
        (le_trans zero_le_one hCraw)
    _ = C*(R.receiverRetainedEnergy U/q.epsilon+Q) := by dsimp [C]; ring
    _ ≤ C*((p.u⁻¹+Croot)*(E+X)) := mul_le_mul_of_nonneg_left htotal hC0
    _ = (C*(p.u⁻¹+Croot))*(E+X) := by ring
    _ ≤ max 1 (C*(p.u⁻¹+Croot))*(E+X) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hE0 hX0)

/-- A division-free scalar absorption, valid also for a zero root state. -/
theorem stationary_quadratic_absorption {E X B : ℝ}
    (hE : 0 ≤ E) (hX : 0 ≤ X) (hB : 0 ≤ B)
    (hquad : E^2 ≤ B*X*(E+X)) : E ≤ (B+1)*X := by
  by_contra h
  have hgap : 0 < E-(B+1)*X := by linarith
  have hsum : 0 < E+X := by
    have hbase := mul_nonneg (show 0 ≤ B+1 by linarith) hX
    linarith
  have hpositive := mul_pos hgap hsum
  have hid : (E-(B+1)*X)*(E+X)=E^2-B*X*(E+X)-X^2 := by ring
  rw [hid] at hpositive
  nlinarith [sq_nonneg X]

/-- Genuine bounds for the original stationary minimizer and its entire
central velocity. The upper action is fixed before the later geometry;
the actual cap is required only to lie below that one action. -/
theorem normalizedMinimizer_uniform_energy_velocity (hk : 0 < k) (hp : Positive alpha p)
    (V : RealAction (PlanarState k alpha)) (hV : actionPSD V) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (q : Parameters), q.u=p.u → q.eta=p.eta →
      ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
        actionLE (R.normalizedCap hk) V → ∀ x : PlanarState k alpha,
        R.normalizedMinimizerEnergy hk x ≤ C*stateSq x ∧
        stateSq (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)) ≤
          C*stateSq x := by
  obtain ⟨A,hA,delta,hd,hd6,hcontrol⟩ := normalizedCentralVelocity_uniform_bound hk hp
  obtain ⟨M,hM,hmixed⟩ := stationaryEnergy_state_mixed_bound V hV
  let C : ℝ := max 1 (max (M*A+1) (A*(M*A+2)))
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  refine ⟨C,le_max_left _ _,delta,hd,hd6,?_⟩
  intro q hu heta R he hcap x
  let E : ℝ := R.normalizedMinimizerEnergy hk x
  let X : ℝ := stateSq x
  let W : ℝ := stateSq (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x))
  have hE0 : 0 ≤ E := R.normalizedMinimizerEnergy_nonnegative hk x
  have hX0 : 0 ≤ X := stateSq_nonneg x
  have hcontrol' : W ≤ A*(E+X) :=
    hcontrol q hu heta R he x (R.normalizedMinimizer hk x) (R.normalizedMinimizer_root hk x)
  have hquad : E^2 ≤ (M*A)*X*(E+X) := by
    calc
      _ ≤ M*X*W := hmixed q R hk hcap x
      _ ≤ M*X*(A*(E+X)) := mul_le_mul_of_nonneg_left hcontrol' (mul_nonneg hM0 hX0)
      _ = _ := by ring
  have henergy : E ≤ (M*A+1)*X :=
    stationary_quadratic_absorption hE0 hX0 (mul_nonneg hM0 hA0) hquad
  have hvelocity : W ≤ (A*(M*A+2))*X := by
    calc
      _ ≤ A*(E+X) := hcontrol'
      _ ≤ A*((M*A+1)*X+X) :=
        mul_le_mul_of_nonneg_left (add_le_add henergy le_rfl) hA0
      _ = _ := by ring
  constructor
  · exact henergy.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hX0)
  · exact hvelocity.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hX0)

end RitzPk.Completion.Planar
