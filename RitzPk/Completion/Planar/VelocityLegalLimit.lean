import RitzPk.Completion.Planar.VelocityControlCompactness
import RitzPk.Completion.Planar.VelocityRecovery

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

theorem characteristicMismatch_normalized (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U=R.normalizedRoot hk x) :
    R.characteristicMismatch hk U=
      (R.normalizedCentralVelocity hk x U).1.val+
        lineConstant k (R.normalizedRawCommonVelocity hk U)-characteristicVelocity hk alpha x.1.val := by
  rw [R.characteristicMismatch_retainedVelocity hk U,
    R.retainedRootTrace_F_normalized hk x U hU,
    R.retainedRawCentralVelocity_normalized hk x U hU 0]
  rfl

theorem normalizedRawCommonVelocity_eq_characteristic_anchor (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U=R.normalizedRoot hk x) :
    R.normalizedRawCommonVelocity hk U=lineValue (R.characteristicMismatch hk U) alpha := by
  rw [R.characteristicMismatch_normalized hk x U hU]
  change _=lineValue (R.normalizedCentralVelocity hk x U).1.val alpha+
    R.normalizedRawCommonVelocity hk U-lineValue (characteristicVelocity hk alpha x.1.val) alpha
  rw [show lineValue (R.normalizedCentralVelocity hk x U).1.val alpha = 0 from
        (R.normalizedCentralVelocity hk x U).1.property,characteristicVelocity_anchor,
    zero_add,sub_zero]

end PhysicalModel

/-- The all-index reciprocal coefficient budget controls every fixed
polynomial evaluation, including the raw common anchor. -/
theorem characteristicMismatch_value_tendsto_zero (hk : 0 < k)
    (Q : PhysicalSequence alpha) (K : ℕ → ℝ)
    (hK : ∀ j, 1 ≤ K j)
    (hbound : ∀ j x, coefficientSq ((Q.model j).characteristicMismatch hk
        ((Q.model j).normalizedMinimizer hk x)) ≤
      (K j)^2*((Q.parameters j).eta/(Q.parameters j).u)*stateSq x)
    (hpay : ∀ j, K j*Real.sqrt ((Q.parameters j).eta/(Q.parameters j).u) ≤ physicalSequenceScale j)
    (x : PlanarState k alpha) (t : ℝ) :
    Tendsto (fun j => lineValue ((Q.model j).characteristicMismatch hk
      ((Q.model j).normalizedMinimizer hk x)) t) atTop (𝓝 0) := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  let q : ℕ → totalDegreeSpace 1 k := fun j =>
    (Q.model j).characteristicMismatch hk ((Q.model j).normalizedMinimizer hk x)
  have hpos : actionPositive (trialLineCoefficientAction k) := by
    intro f hf
    simpa only [trialLineCoefficientAction_diagonal] using coefficientSq_positive f hf
  have hsym : actionSymmetric (trialLineCoefficientAction k) := by
    intro f g
    simp only [trialLineCoefficientAction,LinearMap.sum_apply,pullAction_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm (trialCoefficientLinear k i f) (trialCoefficientLinear k i g)
  let C := positiveFunctionalRadius (trialLineCoefficientAction k) hpos (lineEval k t)
  have hC : 0 ≤ C := positiveFunctionalRadius_nonneg _ _ _
  have hcoef (j : ℕ) : coefficientSq (q j) ≤ (physicalSequenceScale j)^2*stateSq x := by
    have hr : 0 ≤ (Q.parameters j).eta/(Q.parameters j).u :=
      div_nonneg (Q.model j).positive.eta_pos.le (Q.model j).positive.u_pos.le
    have hsquare := (sq_le_sq₀
      (mul_nonneg (le_trans zero_le_one (hK j)) (Real.sqrt_nonneg _))
      (physicalSequenceScale_pos j).le).mpr (hpay j)
    rw [mul_pow,Real.sq_sqrt hr] at hsquare
    exact (hbound j x).trans (mul_le_mul_of_nonneg_right hsquare (stateSq_nonneg x))
  have habs (j : ℕ) : |lineValue (q j) t| ≤ C*physicalSequenceScale j*Real.sqrt (stateSq x) := by
    have h := positiveFunctional_bound (trialLineCoefficientAction k) hpos hsym (lineEval k t) (q j)
    rw [trialLineCoefficientAction_diagonal] at h
    have hsqrt : Real.sqrt (coefficientSq (q j)) ≤ physicalSequenceScale j*Real.sqrt (stateSq x) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _)
        (mul_nonneg (physicalSequenceScale_pos j).le (Real.sqrt_nonneg _))).mp
      rw [Real.sq_sqrt (coefficientSq_nonneg _),mul_pow,Real.sq_sqrt (stateSq_nonneg x)]
      exact hcoef j
    exact h.trans (by
      have hb := mul_le_mul_of_nonneg_left hsqrt hC
      simpa only [mul_assoc] using hb)
  have hlimit : Tendsto (fun j => C*physicalSequenceScale j*Real.sqrt (stateSq x)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (physicalSequenceScale_zero.const_mul C).mul_const (Real.sqrt (stateSq x))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [neg_zero] using hlimit.neg) hlimit
    (fun j => (abs_le.mp (habs j)).1) (fun j => (abs_le.mp (habs j)).2)

/-- Coefficient convergence of the entire velocity, together with
the actual paid mismatch, forces the exact original legal constraint. -/
theorem minimizingControl_limit_legal (hk : 0 < k)
    (Q : PhysicalSequence alpha) (K : ℕ → ℝ) (hK : ∀ j, 1 ≤ K j)
    (hbound : ∀ j x, coefficientSq ((Q.model j).characteristicMismatch hk
        ((Q.model j).normalizedMinimizer hk x)) ≤
      (K j)^2*((Q.parameters j).eta/(Q.parameters j).u)*stateSq x)
    (hpay : ∀ j, K j*Real.sqrt ((Q.parameters j).eta/(Q.parameters j).u) ≤ physicalSequenceScale j)
    (x v : PlanarState k alpha)
    (hvelocity : StateConverges (fun j => (Q.model j).normalizedCentralVelocity hk x
      ((Q.model j).normalizedMinimizer hk x)) v) : LegalVelocity hk x v := by
  have hcommon : Tendsto (fun j => (Q.model j).normalizedRawCommonVelocity hk
      ((Q.model j).normalizedMinimizer hk x)) atTop (𝓝 0) := by
    have heq (j : ℕ) := (Q.model j).normalizedRawCommonVelocity_eq_characteristic_anchor hk x
      ((Q.model j).normalizedMinimizer hk x) ((Q.model j).normalizedMinimizer_root hk x)
    simpa only [heq] using
      characteristicMismatch_value_tendsto_zero hk Q K hK hbound hpay x alpha
  change v.1.val=characteristicVelocity hk alpha x.1.val
  apply lineValue_injective
  funext t
  let L : PlanarState k alpha →ₗ[ℝ] ℝ := (lineEval k t).comp (stateBlockLinear k alpha 0)
  have hstate := stateLinear_tendsto L
    (fun j => (Q.model j).normalizedCentralVelocity hk x ((Q.model j).normalizedMinimizer hk x))
    v hvelocity
  have hexpression := (hstate.add hcommon).sub_const (lineValue (characteristicVelocity hk alpha x.1.val) t)
  have hvalue (j : ℕ) : lineValue ((Q.model j).characteristicMismatch hk
      ((Q.model j).normalizedMinimizer hk x)) t=
      L ((Q.model j).normalizedCentralVelocity hk x ((Q.model j).normalizedMinimizer hk x))+
        (Q.model j).normalizedRawCommonVelocity hk ((Q.model j).normalizedMinimizer hk x)-
          lineValue (characteristicVelocity hk alpha x.1.val) t := by
    rw [(Q.model j).characteristicMismatch_normalized hk x _ ((Q.model j).normalizedMinimizer_root hk x)]
    rfl
  have hz := characteristicMismatch_value_tendsto_zero hk Q K hK hbound hpay x t
  simp only [hvalue] at hz
  have he := tendsto_nhds_unique hexpression hz
  change lineValue v.1.val t+0-lineValue (characteristicVelocity hk alpha x.1.val) t=0 at he
  linarith

/-- One actual prepared family now has cap convergence, legal limits
of every complete optimizing control, and actual all-legal recovery.
The remaining original asymptotics field is the varying-field lower
variational inequality; the finite all-field lower budget is retained. -/
theorem physicalCapPreparation_control_recovery_exists_ordered (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) (T : OrderedPhysicalTolerances) :
    ∃ (C : PreparedPhysicalCaps (alpha := alpha) hk) (P : RealAction (PlanarState k alpha))
      (K : ℕ → ℝ),
      actionSymmetric P ∧ actionPSD P ∧ actionLE P C.V ∧
      (∀ x y, Tendsto (fun j => (C.sequence.model j).normalizedCap hk x y) atTop (𝓝 (P x y))) ∧
      (∀ x, ∃ v : PlanarState k alpha, LegalVelocity hk x v ∧
        StateConverges (fun j => (C.sequence.model j).normalizedCentralVelocity hk x
          ((C.sequence.model j).normalizedMinimizer hk x)) v) ∧
      (∀ j, 1 ≤ K j) ∧
      (∀ j x, coefficientSq ((C.sequence.model j).characteristicMismatch hk
          ((C.sequence.model j).normalizedMinimizer hk x)) ≤
        (K j)^2*((C.sequence.parameters j).eta/(C.sequence.parameters j).u)*stateSq x) ∧
      (∀ j, K j*Real.sqrt ((C.sequence.parameters j).eta/(C.sequence.parameters j).u) ≤ physicalSequenceScale j) ∧
      (∀ j t, t ∈ Icc (0:ℝ) 1 →
        |((C.sequence.parameters j).eta/3)*(11/4-2*((C.sequence.parameters j).u+
          (1-(C.sequence.parameters j).u)*t))| ≤ physicalSequenceScale j) ∧
      (∀ j x (U : (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k),
        ((C.sequence.model j).response k hk).root U=(C.sequence.model j).normalizedRoot hk x →
        (C.sequence.model j).normalizedLeadingMinimum hk U ≤
          (1+physicalSequenceScale j)*(((C.sequence.parameters j).u/(C.sequence.parameters j).epsilon)*
            ((C.sequence.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x) ∧
      (∀ x v, LegalVelocity hk x v →
        ∃ U : ∀ j, (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k,
          (∀ j, ((C.sequence.model j).response k hk).root (U j)=(C.sequence.model j).normalizedRoot hk x) ∧
          StateConverges (fun j => (C.sequence.model j).normalizedCentralVelocity hk x (U j)) v ∧
          Tendsto (fun j => (C.sequence.model j).finiteResidual hk x (U j)) atTop
            (𝓝 (runningCost hk x v+2*P x v))) ∧
      Nonempty (OrderedPhysicalWitness T C.sequence) := by
  obtain ⟨C,P,K,hPs,hP,hPV,hcap,hK,hchar,hpay,hcontact,hlower,hrecovery,hresidual,⟨hordered⟩⟩ :=
    physicalCapPreparation_recovery_exists_ordered hk ha ha' hgeometry strip T
  obtain ⟨sigma,hsigma,M,hcontrol⟩ := normalizedMinimizer_controls_subsequence hk C hlower
  let D := C.reindex hk sigma hsigma.tendsto_atTop
  have hcharD (j : ℕ) (x : PlanarState k alpha) := hchar (sigma j) x
  have hpayD (j : ℕ) : K (sigma j)*Real.sqrt
      ((D.sequence.parameters j).eta/(D.sequence.parameters j).u) ≤ physicalSequenceScale j :=
    (hpay (sigma j)).trans (physicalSequenceScale_subsequence hsigma j)
  refine ⟨D,P,(fun j => K (sigma j)),hPs,hP,hPV,?_,?_,(fun j => hK (sigma j)),hcharD,hpayD,?_,?_,?_,?_⟩
  · intro x y
    exact (hcap x y).comp hsigma.tendsto_atTop
  · intro x
    exact ⟨M x,minimizingControl_limit_legal hk D.sequence (fun j => K (sigma j))
      (fun j => hK (sigma j)) hcharD hpayD x (M x) (hcontrol x),hcontrol x⟩
  · intro j t ht
    exact (hcontact (sigma j) t ht).trans (physicalSequenceScale_subsequence hsigma j)
  · intro j x U hU
    have h := hlower (sigma j) x U hU
    have hscale := physicalSequenceScale_subsequence hsigma j
    have hE : 0 ≤ ((D.sequence.parameters j).u/(D.sequence.parameters j).epsilon)*
        ((D.sequence.model j).response k hk).bare U U := mul_nonneg
      (div_nonneg (D.sequence.model j).positive.u_pos.le (D.sequence.model j).positive.epsilon_pos.le)
      (actionPositive_psd _ ((D.sequence.model j).response k hk).barePos U)
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right hscale 1) hE)
      (mul_le_mul_of_nonneg_right hscale (stateSq_nonneg x)))
  · intro x v hv
    obtain ⟨U,hroot,hvelocity,hres⟩ := hrecovery x v hv
    refine ⟨fun j => U (sigma j),(fun j => hroot (sigma j)),?_,hres.comp hsigma.tendsto_atTop⟩
    intro block a
    exact (hvelocity block a).comp hsigma.tendsto_atTop

  · exact ⟨hordered.reindex sigma hsigma⟩

/-- The original all-control/recovery statement is unchanged. The
ordered companion retains the additional same-family witnesses through
the second genuine, common control subsequence. -/
theorem physicalCapPreparation_control_recovery_exists (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) :
    ∃ (C : PreparedPhysicalCaps (alpha := alpha) hk) (P : RealAction (PlanarState k alpha))
      (K : ℕ → ℝ),
      actionSymmetric P ∧ actionPSD P ∧ actionLE P C.V ∧
      (∀ x y, Tendsto (fun j => (C.sequence.model j).normalizedCap hk x y) atTop (𝓝 (P x y))) ∧
      (∀ x, ∃ v : PlanarState k alpha, LegalVelocity hk x v ∧
        StateConverges (fun j => (C.sequence.model j).normalizedCentralVelocity hk x
          ((C.sequence.model j).normalizedMinimizer hk x)) v) ∧
      (∀ j, 1 ≤ K j) ∧
      (∀ j x, coefficientSq ((C.sequence.model j).characteristicMismatch hk
          ((C.sequence.model j).normalizedMinimizer hk x)) ≤
        (K j)^2*((C.sequence.parameters j).eta/(C.sequence.parameters j).u)*stateSq x) ∧
      (∀ j, K j*Real.sqrt ((C.sequence.parameters j).eta/(C.sequence.parameters j).u) ≤ physicalSequenceScale j) ∧
      (∀ j t, t ∈ Icc (0:ℝ) 1 →
        |((C.sequence.parameters j).eta/3)*(11/4-2*((C.sequence.parameters j).u+
          (1-(C.sequence.parameters j).u)*t))| ≤ physicalSequenceScale j) ∧
      (∀ j x (U : (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k),
        ((C.sequence.model j).response k hk).root U=(C.sequence.model j).normalizedRoot hk x →
        (C.sequence.model j).normalizedLeadingMinimum hk U ≤
          (1+physicalSequenceScale j)*(((C.sequence.parameters j).u/(C.sequence.parameters j).epsilon)*
            ((C.sequence.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x) ∧
      (∀ x v, LegalVelocity hk x v →
        ∃ U : ∀ j, (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k,
          (∀ j, ((C.sequence.model j).response k hk).root (U j)=(C.sequence.model j).normalizedRoot hk x) ∧
          StateConverges (fun j => (C.sequence.model j).normalizedCentralVelocity hk x (U j)) v ∧
          Tendsto (fun j => (C.sequence.model j).finiteResidual hk x (U j)) atTop
            (𝓝 (runningCost hk x v+2*P x v))) := by
  obtain ⟨C,P,K,hPs,hP,hPV,hcap,hcontrols,hK,hchar,hpay,hcontact,hlower,hrec,_⟩ :=
    physicalCapPreparation_control_recovery_exists_ordered hk ha ha' hgeometry strip
      OrderedPhysicalTolerances.unit
  exact ⟨C,P,K,hPs,hP,hPV,hcap,hcontrols,hK,hchar,hpay,hcontact,hlower,hrec⟩

end RitzPk.Completion.Planar
