import RitzPk.Completion.Planar.CharacteristicSequence
import RitzPk.Completion.Planar.VelocityLeadingFormula
import RitzPk.Completion.Planar.SourceMidpointUniform

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def normalizedRawCommonVelocity (_hk : 0 < k) (U : R.geometry.Gauge R.traceGeometry k) : ℝ :=
  p.epsilon⁻¹*R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U R.traceGeometry.anchor

def normalizedLeadingMinimum (U : R.geometry.Gauge R.traceGeometry k) : ℝ :=
  p.u*∑ e : Fin 4, collarMinimumEnergy hk (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (R.retainedRootTrace hk U e)
      (R.retainedRawCentralVelocity hk U e)

theorem normalizedLeadingMinimum_eq_state (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U=R.normalizedRoot hk x) :
    R.normalizedLeadingMinimum hk U=
      p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x)
        (shortScaleInv p.u (R.normalizedCentralVelocity hk x U))
        (R.normalizedRawCommonVelocity hk U) := by
  unfold normalizedLeadingMinimum velocityCollarMinimumTotal
  simp only [R.retainedRootTrace_normalizedRoot hk x U hU,
    R.retainedRawCentralVelocity_normalized hk x U hU,rawVelocityEdgeLinear_apply,
    velocityLiteralEdge,velocityRawEdge,normalizedRawCommonVelocity]

theorem normalizedVelocityTrial_raw_common (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    R.normalizedRawCommonVelocity hk (R.normalizedVelocityTrial hk strip he hsg x v c)=c := by
  unfold normalizedRawCommonVelocity normalizedVelocityTrial
  rw [velocityTrialModelGauge_raw_central,R.trace_value_anchor_zero,zero_add]
  rw [← mul_assoc,inv_mul_cancel₀ R.positive.epsilon_pos.ne',one_mul]

theorem normalizedVelocityTrial_leading (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    R.normalizedLeadingMinimum hk (R.normalizedVelocityTrial hk strip he hsg x v c)=
      p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c := by
  rw [R.normalizedLeadingMinimum_eq_state hk x _
    (R.normalizedVelocityTrial_root hk strip he hsg x v c),
    R.normalizedVelocityTrial_velocity,R.normalizedVelocityTrial_raw_common]

end PhysicalModel

/-- Later widths pay both the relative full-energy error and the
complete normalized-root coefficient error. Constants do not become
uniform in u; they are absorbed by the actual final-width choice. -/
theorem normalizedLeadingMinimum_final_threshold (hk : 0 < k)
    (u eta tau : ℝ) (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p),
        p.u=u → p.eta=eta → p.epsilon < delta →
        ∀ (x : PlanarState k alpha) (U : R.geometry.Gauge R.traceGeometry k),
          (R.response k hk).root U=R.normalizedRoot hk x →
          R.normalizedLeadingMinimum hk U ≤
            (1+tau)*((p.u/p.epsilon)*(R.response k hk).bare U U)+tau*stateSq x := by
  classical
  by_cases hex : ∃ q : Parameters, Positive alpha q ∧ q.u=u ∧ q.eta=eta
  · obtain ⟨q,hq,hqu,hqeta⟩ := hex
    obtain ⟨C,hC,delta,hd,hd6,hbound⟩ := sourceMidpoint_physical_bare_uniform_lower hk hq
    obtain ⟨B,hB,hroot⟩ := normalizedRootTrace_stateSq_bound (alpha := alpha) hk u
    have hu : 0 < u := hqu ▸ hq.u_pos
    have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
    let D : ℝ := C*(1+u*B)
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨min delta (tau/D),lt_min hd (div_pos htau hD),
      (min_le_left _ _).trans hd6,?_⟩
    intro p R hpu hpeta he x U hU
    have heold : p.epsilon ≤ delta := (he.trans_le (min_le_left _ _)).le
    have hepay : p.epsilon*D ≤ tau :=
      ((lt_div_iff₀ hD).mp (he.trans_le (min_le_right _ _))).le
    have hsmall : p.epsilon*C ≤ tau := by
      have hCB : 0 ≤ p.epsilon*C*(u*B) :=
        mul_nonneg (mul_nonneg R.positive.epsilon_pos.le hC0.le) (mul_nonneg hu.le hB0.le)
      dsimp [D] at hepay
      nlinarith
    have hrootpay : p.epsilon*C*(u*B) ≤ tau := by
      have hCeps : 0 ≤ p.epsilon*C := mul_nonneg R.positive.epsilon_pos.le hC0.le
      dsimp [D] at hepay
      nlinarith
    let E := (p.u/p.epsilon)*(R.response k hk).bare U U
    let X := stateSq x
    let Q := ∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk U e)
    have hE : 0 ≤ E := mul_nonneg
      (div_nonneg R.positive.u_pos.le R.positive.epsilon_pos.le)
      (actionPositive_psd (R.response k hk).bare (R.response k hk).barePos U)
    have hX : 0 ≤ X := stateSq_nonneg x
    have hQ : Q ≤ B*X := by
      simpa only [Q,X,R.retainedRootTrace_normalizedRoot hk x U hU,hpu] using hroot x
    have hraw := hbound p (hpu.trans hqu.symm) (hpeta.trans hqeta.symm) R heold U
    have hscaled := mul_le_mul_of_nonneg_left hraw R.positive.u_pos.le
    have hid : p.u*((1+p.epsilon*C)*((R.response k hk).bare U U/p.epsilon)+
        p.epsilon*C*Q)=(1+p.epsilon*C)*E+p.epsilon*C*p.u*Q := by
      dsimp [E]
      field_simp [R.positive.epsilon_pos.ne'] <;> ring
    change R.normalizedLeadingMinimum hk U ≤
      p.u*((1+p.epsilon*C)*((R.response k hk).bare U U/p.epsilon)+p.epsilon*C*Q) at hscaled
    rw [hid] at hscaled
    have hqscaled := mul_le_mul_of_nonneg_left hQ
      (mul_nonneg (mul_nonneg R.positive.epsilon_pos.le hC0.le) R.positive.u_pos.le)
    have hpayscaled := mul_le_mul_of_nonneg_right hrootpay hX
    have henergy := mul_le_mul_of_nonneg_right hsmall hE
    rw [hpu] at hqscaled
    rw [hpu] at hscaled
    change R.normalizedLeadingMinimum hk U ≤ (1+tau)*E+tau*X
    nlinarith [hscaled,hqscaled,hpayscaled,henergy]
  · refine ⟨1/6,by norm_num,le_rfl,?_⟩
    intro p R hpu hpeta
    exact (hex ⟨p,R.positive,hpu,hpeta⟩).elim

end RitzPk.Completion.Planar
