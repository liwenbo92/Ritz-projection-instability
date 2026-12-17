import RitzPk.Completion.Planar.VelocityMinimizerTracking
import RitzPk.Completion.Planar.VelocityTrialMixedError

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def normalizedCurrentControlInput (x : PlanarState k alpha) : VelocityTrialInput k alpha :=
  (x,R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x),
    R.normalizedRawCommonVelocity hk (R.normalizedMinimizer hk x))

theorem normalizedCurrentControlInput_sq_le (x : PlanarState k alpha) :
    velocityInputSq (R.normalizedCurrentControlInput hk x) ≤
      R.normalizedCurrentControlSize hk x :=
  le_add_of_nonneg_right (R.normalizedMinimizerEnergy_nonnegative hk x)

def normalizedBareAction : RealAction (R.geometry.Gauge R.traceGeometry k) :=
  (p.u/p.epsilon) • (R.response k hk).bare

@[simp] theorem normalizedBareAction_apply (U V : R.geometry.Gauge R.traceGeometry k) :
    R.normalizedBareAction hk U V=(p.u/p.epsilon)*(R.response k hk).bare U V := rfl

@[simp] theorem normalizedBareAction_diagonal (U : R.geometry.Gauge R.traceGeometry k) :
    R.normalizedBareAction hk U U=R.normalizedBareEnergy hk U := rfl

theorem normalizedBareAction_symmetric : actionSymmetric (R.normalizedBareAction hk) := by
  intro U V
  rw [R.normalizedBareAction_apply,R.normalizedBareAction_apply,(R.response k hk).bareSymm]

theorem normalizedBareAction_nonnegative : actionPSD (R.normalizedBareAction hk) :=
  fun U => R.normalizedBareEnergy_nonnegative hk U

end PhysicalModel

theorem normalizedCurrentControl_mixed_error_ordered (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : Positive alpha q)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧ delta ≤ q.epsilon ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha) (z : VelocityTrialInput k alpha),
          |R.normalizedBareAction hk (R.normalizedMinimizer hk x)
              (R.normalizedVelocityTrial hk strip he hsg z.1 z.2.1 z.2.2)-
            normalizedVelocityLeadingAction hk p (R.normalizedCurrentControlInput hk x) z| ≤
              Real.sqrt p.epsilon*C*Real.sqrt (R.normalizedCurrentControlSize hk x)*
                Real.sqrt (velocityInputSq z) := by
  obtain ⟨A,hA,deltaA,hdA,hdA6,hdAq,hgap⟩ :=
    normalizedCurrentControlDeviation_energy_ordered hk strip q hq hqsg
  obtain ⟨B,hB,deltaB,hdB,hdB6,hdBq,hmixed⟩ :=
    normalizedVelocityTrial_mixed_error_ordered hk strip q hq hqsg
  obtain ⟨N,hN,hleading⟩ := normalizedVelocityLeadingAction_uniform_bound hk alpha q.u q.eta
  obtain ⟨J,hJ,hupper⟩ :=
    normalizedVelocityTrial_bare_ordered_upper hk strip q hq.epsilon_pos hqsg
  let K : ℝ := N+J
  let C : ℝ := 1+Real.sqrt (A*K)+3*B
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hJ0 : 0 ≤ J := le_trans zero_le_one hJ
  have hK0 : 0 ≤ K := add_nonneg (zero_le_one.trans hN) hJ0
  have hC : 1 ≤ C := by dsimp [C]; linarith only [Real.sqrt_nonneg (A*K),hB0]
  refine ⟨C,hC,min deltaA deltaB,lt_min hdA hdB,
    (min_le_left _ _).trans hdA6,(min_le_left _ _).trans hdAq,?_⟩
  intro p R hsg hu heta hzeta heps he x z
  let U := R.normalizedMinimizer hk x
  let w := R.normalizedCurrentControlInput hk x
  let T := R.normalizedCurrentControlTrial hk strip he hsg x
  let D := R.normalizedCurrentControlDeviation hk strip he hsg x
  let W := R.normalizedVelocityTrial hk strip he hsg z.1 z.2.1 z.2.2
  let Q := R.normalizedCurrentControlSize hk x
  let I := velocityInputSq z
  let G := R.normalizedBareAction hk
  have hpA := heps.trans_le (min_le_left deltaA deltaB)
  have hpB := heps.trans_le (min_le_right deltaA deltaB)
  have hpq : p.epsilon < q.epsilon := hpA.trans_le hdAq
  have hp1 : p.epsilon ≤ 1 := by linarith only [he]
  have hQ0 : 0 ≤ Q := R.normalizedCurrentControlSize_nonnegative hk x
  have hI0 : 0 ≤ I := velocityInputSq_nonnegative z
  have hD : G D D ≤ p.epsilon*A*Q := hgap p R hsg hu heta hzeta hpA he x
  have hW : G W W ≤ K*I := by
    have hup := hupper p R hsg hu heta hzeta hpq he z.1 z.2.1 z.2.2
    have hM := hleading p hu heta z
    rw [normalizedVelocityLeadingAction_diagonal hk p R.positive] at hM
    have hpay := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp1 hJ0) hI0
    change G W W ≤ _ at hup
    rw [show K = N+J from rfl,add_mul]
    rw [mul_one] at hpay
    exact hup.trans (add_le_add hM hpay)
  have hcs := action_cauchy_sq G (R.normalizedBareAction_symmetric hk)
    (R.normalizedBareAction_nonnegative hk) D W
  have hprod := mul_le_mul hD hW (R.normalizedBareAction_nonnegative hk W)
    (mul_nonneg (mul_nonneg R.positive.epsilon_pos.le hA0) hQ0)
  have hsquare : (Real.sqrt p.epsilon*Real.sqrt (A*K)*Real.sqrt Q*Real.sqrt I)^2=
      (p.epsilon*A*Q)*(K*I) := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt R.positive.epsilon_pos.le,
      Real.sq_sqrt (mul_nonneg hA0 hK0),Real.sq_sqrt hQ0,Real.sq_sqrt hI0]
    ring
  have hcross : |G D W| ≤ Real.sqrt p.epsilon*Real.sqrt (A*K)*Real.sqrt Q*Real.sqrt I := by
    have hnonneg : 0 ≤ Real.sqrt p.epsilon*Real.sqrt (A*K)*Real.sqrt Q*Real.sqrt I := by positivity
    have htotal := hcs.trans hprod
    rw [← hsquare,← sq_abs] at htotal
    exact (sq_le_sq₀ (abs_nonneg _) hnonneg).mp htotal
  have htrial := hmixed p R hsg hu heta hzeta hpB he w z
  change |G T W-normalizedVelocityLeadingAction hk p w z| ≤
    3*(p.epsilon*B)*Real.sqrt (velocityInputSq w)*Real.sqrt I at htrial
  have hiw : velocityInputSq w ≤ Q := R.normalizedCurrentControlInput_sq_le hk x
  have hepssqrt : p.epsilon ≤ Real.sqrt p.epsilon := by
    apply (sq_le_sq₀ R.positive.epsilon_pos.le (Real.sqrt_nonneg p.epsilon)).mp
    rw [Real.sq_sqrt R.positive.epsilon_pos.le]
    rw [sq]
    exact mul_le_of_le_one_right R.positive.epsilon_pos.le hp1
  have htrial' : |G T W-normalizedVelocityLeadingAction hk p w z| ≤
      Real.sqrt p.epsilon*(3*B)*Real.sqrt Q*Real.sqrt I := by
    have hcoef : 3*(p.epsilon*B) ≤ Real.sqrt p.epsilon*(3*B) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right hepssqrt (by positivity)
    exact htrial.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hcoef (Real.sqrt_le_sqrt hiw) (Real.sqrt_nonneg _)
        (by positivity)) (Real.sqrt_nonneg _))
  have hid : G U W-normalizedVelocityLeadingAction hk p w z=
      (G T W-normalizedVelocityLeadingAction hk p w z)-G D W := by
    change G U W-normalizedVelocityLeadingAction hk p w z=
      (G T W-normalizedVelocityLeadingAction hk p w z)-G (T-U) W
    rw [map_sub,LinearMap.sub_apply]
    ring
  have hpay : Real.sqrt (A*K)+3*B ≤ C := by dsimp [C]; linarith only [zero_le_one (α := ℝ)]
  change |G U W-normalizedVelocityLeadingAction hk p w z| ≤ _
  rw [hid]
  calc
    _ ≤ |G T W-normalizedVelocityLeadingAction hk p w z|+|G D W| := abs_sub _ _
    _ ≤ Real.sqrt p.epsilon*(3*B)*Real.sqrt Q*Real.sqrt I+
      Real.sqrt p.epsilon*Real.sqrt (A*K)*Real.sqrt Q*Real.sqrt I := add_le_add htrial' hcross
    _ = Real.sqrt p.epsilon*(Real.sqrt (A*K)+3*B)*Real.sqrt Q*Real.sqrt I := by ring
    _ ≤ Real.sqrt p.epsilon*C*Real.sqrt Q*Real.sqrt I := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpay (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)

/-- The geometry-only tolerance is fixed before the actual later model
or its cap. The all-input square-root factors are kept on the conclusion. -/
theorem normalizedCurrentControl_mixed_final_threshold (hk : 0 < k)
    (strip : FullStripLift k) (u eta zeta tau : ℝ) (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=u → p.eta=eta → p.zeta=zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha) (z : VelocityTrialInput k alpha),
          |R.normalizedBareAction hk (R.normalizedMinimizer hk x)
              (R.normalizedVelocityTrial hk strip he hsg z.1 z.2.1 z.2.2)-
            normalizedVelocityLeadingAction hk p (R.normalizedCurrentControlInput hk x) z| ≤
              tau*Real.sqrt (R.normalizedCurrentControlSize hk x)*Real.sqrt (velocityInputSq z) := by
  classical
  by_cases hex : ∃ q : Parameters, q.u=u ∧ q.eta=eta ∧ q.zeta=zeta ∧
      Positive alpha q ∧ FullSigns alpha q.u q.eta q.zeta q.epsilon
  · obtain ⟨q,hqu,hqeta,hqzeta,hq,hqsg⟩ := hex
    obtain ⟨C,hC,delta,hd,hd6,hdq,hbound⟩ :=
      normalizedCurrentControl_mixed_error_ordered hk strip q hq hqsg
    have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
    refine ⟨min delta (tau^2/C^2),lt_min hd (div_pos (sq_pos_of_pos htau)
      (sq_pos_of_pos hC0)),(min_le_left _ _).trans hd6,?_⟩
    intro p R hsg hpu hpeta hpzeta heps he x z
    have hwidth : p.epsilon < delta := heps.trans_le (min_le_left _ _)
    have hpayed : p.epsilon*C^2 ≤ tau^2 :=
      ((lt_div_iff₀ (sq_pos_of_pos hC0)).mp (heps.trans_le (min_le_right _ _))).le
    have hsq : (Real.sqrt p.epsilon*C)^2=p.epsilon*C^2 := by
      rw [mul_pow,Real.sq_sqrt R.positive.epsilon_pos.le]
    have hpay : Real.sqrt p.epsilon*C ≤ tau := by
      exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hC0.le) htau.le).mp (hsq.le.trans hpayed)
    exact (hbound p R hsg (hpu.trans hqu.symm) (hpeta.trans hqeta.symm)
      (hpzeta.trans hqzeta.symm) hwidth he x z).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpay (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · refine ⟨1/6,by norm_num,le_rfl,?_⟩
    intro p R hsg hpu hpeta hpzeta
    exact (hex ⟨p,hpu,hpeta,hpzeta,R.positive,hsg⟩).elim

end RitzPk.Completion.Planar
