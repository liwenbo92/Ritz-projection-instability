import RitzPk.Completion.Planar.NormalizedBareEnergy
import RitzPk.Completion.Planar.VelocityLowerBound
import RitzPk.Completion.Planar.FiniteResponse
import RitzPk.Completion.Core.RelativeBilinearBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- An actual full-frame trial at the actual minimizing complete controls. -/
def normalizedCurrentControlTrial (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) : R.geometry.Gauge R.traceGeometry k :=
  R.normalizedVelocityTrial hk strip he hsg x
    (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x))
    (R.normalizedRawCommonVelocity hk (R.normalizedMinimizer hk x))

/-- The sign is trial minus actual minimizer throughout this file. -/
def normalizedCurrentControlDeviation (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) : R.geometry.Gauge R.traceGeometry k :=
  R.normalizedCurrentControlTrial hk strip he hsg x-R.normalizedMinimizer hk x

/-- Complete root, complete velocity, raw scalar and actual bare energy.
This is a quantity to be bounded later on the same selected sequence. -/
def normalizedCurrentControlSize (x : PlanarState k alpha) : ℝ :=
  velocityInputSq (x,R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x),
    R.normalizedRawCommonVelocity hk (R.normalizedMinimizer hk x))+
      R.normalizedMinimizerEnergy hk x

theorem normalizedCurrentControlSize_nonnegative (x : PlanarState k alpha) :
    0 ≤ R.normalizedCurrentControlSize hk x :=
  add_nonneg (velocityInputSq_nonnegative _) (R.normalizedMinimizerEnergy_nonnegative hk x)

theorem normalizedCurrentControlTrial_root (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    (R.response k hk).root (R.normalizedCurrentControlTrial hk strip he hsg x)=
      R.normalizedRoot hk x :=
  R.normalizedVelocityTrial_root hk strip he hsg x _ _

theorem normalizedCurrentControlTrial_velocity (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    R.normalizedCentralVelocity hk x (R.normalizedCurrentControlTrial hk strip he hsg x)=
      R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x) :=
  R.normalizedVelocityTrial_velocity hk strip he hsg x _ _

theorem normalizedCurrentControlTrial_raw_common (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    R.normalizedRawCommonVelocity hk (R.normalizedCurrentControlTrial hk strip he hsg x)=
      R.normalizedRawCommonVelocity hk (R.normalizedMinimizer hk x) :=
  R.normalizedVelocityTrial_raw_common hk strip he hsg x _ _

/-- Equality of the entire raw central velocity on each original edge;
the common scalar has not been removed by the quotient. -/
theorem normalizedCurrentControlTrial_raw_central_velocity (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (e : Fin 4) :
    R.retainedRawCentralVelocity hk (R.normalizedCurrentControlTrial hk strip he hsg x) e=
      R.retainedRawCentralVelocity hk (R.normalizedMinimizer hk x) e := by
  rw [R.retainedRawCentralVelocity_normalized hk x _
    (R.normalizedCurrentControlTrial_root hk strip he hsg x),
    R.retainedRawCentralVelocity_normalized hk x _ (R.normalizedMinimizer_root hk x)]
  change rawVelocityEdgeLinear hk alpha p.u e
      (R.normalizedCentralVelocity hk x (R.normalizedCurrentControlTrial hk strip he hsg x),
        R.normalizedRawCommonVelocity hk (R.normalizedCurrentControlTrial hk strip he hsg x))=_
  rw [R.normalizedCurrentControlTrial_velocity,R.normalizedCurrentControlTrial_raw_common]
  rfl

theorem normalizedCurrentControlDeviation_root (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    (R.response k hk).root (R.normalizedCurrentControlDeviation hk strip he hsg x)=0 := by
  unfold normalizedCurrentControlDeviation
  rw [map_sub,R.normalizedCurrentControlTrial_root,R.normalizedMinimizer_root,sub_self]

theorem normalizedCurrentControlDeviation_central_child (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    (R.response k hk).child (R.childIndex 0)
      (R.normalizedCurrentControlDeviation hk strip he hsg x)=0 := by
  unfold normalizedCurrentControlDeviation normalizedCurrentControlTrial
  rw [map_sub,R.normalizedVelocityTrial_central_child,
    ← R.normalizedCentralTrace_update hk x (R.normalizedMinimizer hk x),
    R.normalizedRoot_normalizedTrace,sub_self]

theorem normalizedCurrentControlDeviation_receiver_child (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    (R.response k hk).child (R.childIndex 1)
      (R.normalizedCurrentControlDeviation hk strip he hsg x)=
        -(R.response k hk).child (R.childIndex 1) (R.normalizedMinimizer hk x) := by
  unfold normalizedCurrentControlDeviation normalizedCurrentControlTrial
  rw [map_sub,R.normalizedVelocityTrial_receiver_child,zero_sub]

/-- Exact full loaded gap. The actual receiver cap remains a separately
displayed nonnegative term before either load is discarded. -/
theorem normalizedCurrentControlDeviation_loaded_gap (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    (p.u/p.epsilon)*(R.response k hk).loaded (R.response k hk).stationaryResponse.S
      (R.normalizedCurrentControlDeviation hk strip he hsg x)
      (R.normalizedCurrentControlDeviation hk strip he hsg x)=
        R.normalizedBareEnergy hk (R.normalizedCurrentControlTrial hk strip he hsg x)-
          R.normalizedMinimizerEnergy hk x-
          R.normalizedCap hk (R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x))
            (R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x))/p.epsilon := by
  let U := R.normalizedMinimizer hk x
  let v := R.normalizedCentralVelocity hk x U
  let c := R.normalizedRawCommonVelocity hk U
  let T := R.normalizedCurrentControlTrial hk strip he hsg x
  have hgap := R.finiteResidual_eq_loaded_gap hk x T
    (R.normalizedCurrentControlTrial_root hk strip he hsg x)
  have htrial := R.normalizedVelocityTrial_residual hk strip he hsg x v c
  change R.finiteResidual hk x T=R.normalizedBareEnergy hk T+
    2*R.normalizedCap hk x v+p.epsilon*R.normalizedCap hk v v at htrial
  have hactual := R.normalizedMinimizer_energy_cancellation hk x
  change R.normalizedMinimizerEnergy hk x+
    R.normalizedCap hk (R.normalizedReceiverTrace hk U) (R.normalizedReceiverTrace hk U)/p.epsilon+
      p.epsilon*R.normalizedCap hk v v= -2*R.normalizedCap hk x v at hactual
  change (p.u/p.epsilon)*(R.response k hk).loaded (R.response k hk).stationaryResponse.S
    (T-U) (T-U)=R.normalizedBareEnergy hk T-R.normalizedMinimizerEnergy hk x-
      R.normalizedCap hk (R.normalizedReceiverTrace hk U) (R.normalizedReceiverTrace hk U)/p.epsilon
  rw [← hgap]
  linarith

theorem normalizedCurrentControlDeviation_bare_le_gap (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    R.normalizedBareEnergy hk (R.normalizedCurrentControlDeviation hk strip he hsg x) ≤
      R.normalizedBareEnergy hk (R.normalizedCurrentControlTrial hk strip he hsg x)-
        R.normalizedMinimizerEnergy hk x := by
  have hbare := mul_le_mul_of_nonneg_left
    ((R.response k hk).loaded_ge_bare (R.response k hk).stationaryResponse.S
      (R.response k hk).stationaryResponse.psd
      (R.normalizedCurrentControlDeviation hk strip he hsg x))
    (div_nonneg R.positive.u_pos.le R.positive.epsilon_pos.le)
  rw [R.normalizedCurrentControlDeviation_loaded_gap hk strip he hsg x] at hbare
  have hload : 0 ≤ R.normalizedCap hk
      (R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x))
      (R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x))/p.epsilon :=
    div_nonneg (R.normalizedCap_nonnegative hk _) R.positive.epsilon_pos.le
  change R.normalizedBareEnergy hk
    (R.normalizedCurrentControlDeviation hk strip he hsg x) ≤ _ at hbare
  linarith

theorem retainedRootTrace_zero_of_root_zero
    (U : R.geometry.Gauge R.traceGeometry k) (hU : (R.response k hk).root U=0)
    (e : Fin 4) : R.retainedRootTrace hk U e=0 := by
  unfold retainedRootTrace
  rw [hU,map_zero]
  exact map_zero (literalCollarTraceLinear hk alpha e)

/-- For the difference the stored midpoint deviation is the complete
pulled-back physical polynomial divided by epsilon, with no root term. -/
theorem normalizedCurrentControlDeviation_midpoint (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (e j : Fin 4) :
    (R.sourceMidpointField hk
      (R.normalizedCurrentControlDeviation hk strip he hsg x) e).cell j=
        p.epsilon⁻¹ • R.sourceMidpointPolynomial
          (R.normalizedCurrentControlDeviation hk strip he hsg x) e j := by
  change p.epsilon⁻¹ • (R.sourceMidpointPolynomial
      (R.normalizedCurrentControlDeviation hk strip he hsg x) e j-
    horizontalPolynomialLinear k (R.retainedRootTrace hk
      (R.normalizedCurrentControlDeviation hk strip he hsg x) e))=_
  rw [R.retainedRootTrace_zero_of_root_zero hk _
    (R.normalizedCurrentControlDeviation_root hk strip he hsg x),map_zero,sub_zero]

end PhysicalModel

/-- One fixed-geometry constant precedes the actual later cap and all
states. The full trial coefficient is one, so the leading minimum cancels. -/
theorem normalizedCurrentControlDeviation_energy_ordered (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : Positive alpha q)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧ delta ≤ q.epsilon ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha),
          R.normalizedBareEnergy hk (R.normalizedCurrentControlDeviation hk strip he hsg x) ≤
            p.epsilon*C*R.normalizedCurrentControlSize hk x := by
  obtain ⟨A,hA,hupper⟩ :=
    normalizedVelocityTrial_bare_ordered_upper hk strip q hq.epsilon_pos hqsg
  obtain ⟨B,hB,delta,hd,hd6,hlower⟩ := sourceMidpoint_physical_bare_uniform_lower hk hq
  obtain ⟨D,hD,hroot⟩ := normalizedRootTrace_stateSq_bound (alpha := alpha) hk q.u
  let J : ℝ := A+B*q.u*D
  let C : ℝ := 1+J+B
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hJ0 : 0 ≤ J := add_nonneg hA0 (mul_nonneg (mul_nonneg hB0 hq.u_pos.le) hD0)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hJC : J ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,min delta q.epsilon,lt_min hd hq.epsilon_pos,
    (min_le_left _ _).trans hd6,min_le_right _ _,?_⟩
  intro p R hsg hu heta hzeta heps he x
  let U := R.normalizedMinimizer hk x
  let v := R.normalizedCentralVelocity hk x U
  let c := R.normalizedRawCommonVelocity hk U
  let T := R.normalizedCurrentControlTrial hk strip he hsg x
  let E := R.normalizedMinimizerEnergy hk x
  let I := velocityInputSq (x,v,c)
  let Q := ∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk U e)
  let M := R.normalizedLeadingMinimum hk U
  have hE0 : 0 ≤ E := R.normalizedMinimizerEnergy_nonnegative hk x
  have hI0 : 0 ≤ I := velocityInputSq_nonnegative _
  have hQ : Q ≤ D*I := by
    have hr : Q ≤ D*stateSq x := by
      simpa only [Q,U,R.retainedRootTrace_normalizedRoot hk x _
        (R.normalizedMinimizer_root hk x),hu] using hroot x
    exact hr.trans (mul_le_mul_of_nonneg_left (velocityInputSq_root_le (x,v,c)) hD0)
  have hlow := hlower p hu heta R
    (heps.trans_le (min_le_left _ _)).le U
  have hlow' := mul_le_mul_of_nonneg_left hlow R.positive.u_pos.le
  change M ≤ p.u*((1+p.epsilon*B)*((R.response k hk).bare U U/p.epsilon)+
    p.epsilon*B*Q) at hlow'
  have hlowid : p.u*((1+p.epsilon*B)*((R.response k hk).bare U U/p.epsilon)+
      p.epsilon*B*Q)=(1+p.epsilon*B)*E+p.epsilon*B*p.u*Q := by
    dsimp [E,PhysicalModel.normalizedMinimizerEnergy,U]
    field_simp [R.positive.epsilon_pos.ne'] <;> ring
  rw [hlowid,hu] at hlow'
  have hqpay := mul_le_mul_of_nonneg_left hQ
    (mul_nonneg (mul_nonneg R.positive.epsilon_pos.le hB0) hq.u_pos.le)
  have hup := hupper p R hsg hu heta hzeta
    (heps.trans_le (min_le_right _ _)) he x v c
  change R.normalizedBareEnergy hk T ≤
    p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c+
      A*p.epsilon*I at hup
  have hM : M=p.u*velocityCollarMinimumTotal hk p
      (shortScaleInv p.u x) (shortScaleInv p.u v) c :=
    R.normalizedLeadingMinimum_eq_state hk x U (R.normalizedMinimizer_root hk x)
  rw [← hM] at hup
  have hgap := R.normalizedCurrentControlDeviation_bare_le_gap hk strip he hsg x
  change R.normalizedBareEnergy hk
    (R.normalizedCurrentControlDeviation hk strip he hsg x) ≤
      R.normalizedBareEnergy hk T-E at hgap
  have hfirst : R.normalizedBareEnergy hk
      (R.normalizedCurrentControlDeviation hk strip he hsg x) ≤
        p.epsilon*(B*E+J*I) := by
    dsimp [J]
    linarith only [hgap,hup,hlow',hqpay]
  have hsum : B*E+J*I ≤ C*(E+I) := by
    have hepay := mul_le_mul_of_nonneg_right hBC hE0
    have hipay := mul_le_mul_of_nonneg_right hJC hI0
    simpa only [mul_add] using add_le_add hepay hipay
  calc
    _ ≤ p.epsilon*(B*E+J*I) := hfirst
    _ ≤ p.epsilon*(C*(E+I)) := mul_le_mul_of_nonneg_left hsum R.positive.epsilon_pos.le
    _ = p.epsilon*C*R.normalizedCurrentControlSize hk x := by
      change p.epsilon*(C*(E+I))=p.epsilon*C*(I+E)
      ring

/-- Every coefficient of the actual retained physical difference divided
by epsilon is small. The bound is quadratic, so its norm is O(sqrt epsilon)
at fixed preceding geometry and fixed actual control-energy size. -/
theorem normalizedCurrentControlDeviation_coefficients_ordered (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : Positive alpha q)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧ delta ≤ q.epsilon ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha),
          (∑ e : Fin 4, ∑ j : Fin 4, ∑ a : Exponent 2 k,
            ((polynomialEvalEquiv 2 k).symm
              ((R.sourceMidpointField hk
                (R.normalizedCurrentControlDeviation hk strip he hsg x) e).cell j) a)^2) ≤
            p.epsilon*C*R.normalizedCurrentControlSize hk x := by
  obtain ⟨A,hA,deltaA,hdA,hdA6,hdAq,henergy⟩ :=
    normalizedCurrentControlDeviation_energy_ordered hk strip q hq hqsg
  obtain ⟨B,hB,deltaB,hdB,hdB6,hcoeff⟩ :=
    sourceMidpoint_physical_uniform_coefficients hk hq
  let C : ℝ := max 1 (B*q.u⁻¹*A)
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hu0 : 0 ≤ q.u⁻¹ := inv_nonneg.mpr hq.u_pos.le
  refine ⟨C,le_max_left _ _,min deltaA deltaB,lt_min hdA hdB,
    (min_le_left _ _).trans hdA6,(min_le_left _ _).trans hdAq,?_⟩
  intro p R hsg hu heta hzeta heps he x
  let D := R.normalizedCurrentControlDeviation hk strip he hsg x
  have hroot (e : Fin 4) : R.retainedRootTrace hk D e=0 :=
    R.retainedRootTrace_zero_of_root_zero hk D
      (R.normalizedCurrentControlDeviation_root hk strip he hsg x) e
  have hc := hcoeff p hu heta R (heps.trans_le (min_le_right _ _)).le D
  simp only [hroot,coefficientSq_zero,zero_add,Finset.sum_const_zero,add_zero] at hc
  have hret := R.retained_normalized_le_bare hk D
  change R.receiverRetainedEnergy D/p.epsilon ≤ p.u⁻¹*R.normalizedBareEnergy hk D at hret
  rw [hu] at hret
  have he0 := henergy p R hsg hu heta hzeta
    (heps.trans_le (min_le_left _ _)) he x
  have hretpay := mul_le_mul_of_nonneg_left hret hB0
  have hep := mul_le_mul_of_nonneg_left he0 (mul_nonneg hB0 hu0)
  have hCpay := mul_le_mul_of_nonneg_right
    (show B*q.u⁻¹*A ≤ C from le_max_right _ _)
    (mul_nonneg R.positive.epsilon_pos.le (R.normalizedCurrentControlSize_nonnegative hk x))
  calc
    _ ≤ B*(R.receiverRetainedEnergy D/p.epsilon) := hc
    _ ≤ B*(q.u⁻¹*R.normalizedBareEnergy hk D) := hretpay
    _ = (B*q.u⁻¹)*R.normalizedBareEnergy hk D := by ring
    _ ≤ (B*q.u⁻¹)*(p.epsilon*A*R.normalizedCurrentControlSize hk x) := hep
    _ = (B*q.u⁻¹*A)*(p.epsilon*R.normalizedCurrentControlSize hk x) := by ring
    _ ≤ C*(p.epsilon*R.normalizedCurrentControlSize hk x) := hCpay
    _ = p.epsilon*C*R.normalizedCurrentControlSize hk x := by ring

/-- A final-width budget depending only on the preceding geometry and
the requested tolerance. The signed positive reference is chosen here,
before the later model or its stationary cap exists. If no such reference
exists, no later model with these preceding parameters can satisfy the
premises either. This eliminates any reference-width circularity. -/
theorem normalizedCurrentControlDeviation_final_threshold (hk : 0 < k)
    (strip : FullStripLift k) (u eta zeta tau : ℝ) (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=u → p.eta=eta → p.zeta=zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha),
          R.normalizedBareEnergy hk (R.normalizedCurrentControlDeviation hk strip he hsg x) ≤
            tau*R.normalizedCurrentControlSize hk x ∧
          (∑ e : Fin 4, ∑ j : Fin 4, ∑ a : Exponent 2 k,
            ((polynomialEvalEquiv 2 k).symm
              ((R.sourceMidpointField hk
                (R.normalizedCurrentControlDeviation hk strip he hsg x) e).cell j) a)^2) ≤
            tau*R.normalizedCurrentControlSize hk x := by
  classical
  by_cases hex : ∃ q : Parameters, q.u=u ∧ q.eta=eta ∧ q.zeta=zeta ∧
      Positive alpha q ∧ FullSigns alpha q.u q.eta q.zeta q.epsilon
  · obtain ⟨q,hqu,hqeta,hqzeta,hq,hqsg⟩ := hex
    obtain ⟨A,hA,deltaA,hdA,hdA6,hdAq,henergy⟩ :=
      normalizedCurrentControlDeviation_energy_ordered hk strip q hq hqsg
    obtain ⟨B,hB,deltaB,hdB,hdB6,hdBq,hcoeff⟩ :=
      normalizedCurrentControlDeviation_coefficients_ordered hk strip q hq hqsg
    let C : ℝ := max A B
    have hC0 : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hA) (le_max_left _ _)
    refine ⟨min deltaA (min deltaB (tau/C)),
      lt_min hdA (lt_min hdB (div_pos htau hC0)),
      (min_le_left _ _).trans hdA6,?_⟩
    intro p R hsg hpu hpeta hpzeta heps he x
    have hpA : p.epsilon < deltaA := heps.trans_le (min_le_left _ _)
    have hpB : p.epsilon < deltaB :=
      (heps.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hpC : p.epsilon*C ≤ tau :=
      ((lt_div_iff₀ hC0).mp
        ((heps.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))).le
    have hpA' : p.epsilon*A ≤ tau :=
      (mul_le_mul_of_nonneg_left (le_max_left A B) R.positive.epsilon_pos.le).trans hpC
    have hpB' : p.epsilon*B ≤ tau :=
      (mul_le_mul_of_nonneg_left (le_max_right A B) R.positive.epsilon_pos.le).trans hpC
    have hsize := R.normalizedCurrentControlSize_nonnegative hk x
    constructor
    · exact (henergy p R hsg (hpu.trans hqu.symm) (hpeta.trans hqeta.symm)
        (hpzeta.trans hqzeta.symm) hpA he x).trans
          (mul_le_mul_of_nonneg_right hpA' hsize)
    · exact (hcoeff p R hsg (hpu.trans hqu.symm) (hpeta.trans hqeta.symm)
        (hpzeta.trans hqzeta.symm) hpB he x).trans
          (mul_le_mul_of_nonneg_right hpB' hsize)
  · refine ⟨1/6,by norm_num,le_rfl,?_⟩
    intro p R hsg hpu hpeta hpzeta
    exact (hex ⟨p,hpu,hpeta,hpzeta,R.positive,hsg⟩).elim

end RitzPk.Completion.Planar
