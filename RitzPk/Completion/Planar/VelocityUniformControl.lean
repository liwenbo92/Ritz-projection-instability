import RitzPk.Completion.Planar.VelocityRegularAction
import RitzPk.Completion.Planar.VelocityTrialSequence

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

/-- A finite coefficient proof of eventual coercivity, relative to
one fixed positive limiting form. The target action may be any fixed
quadratic form on the same complete finite-dimensional space. -/
theorem positiveAction_eventual_domination
    {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (A : ℕ → RealAction X) (L D : RealAction X)
    (hLs : actionSymmetric L) (hLp : actionPositive L)
    (hconv : ∀ x y, Tendsto (fun j => A j x y) atTop (𝓝 (L x y))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ j in atTop, ∀ x, D x x ≤ C*A j x x := by
  let b := Module.finBasis ℝ X
  let K := coordinateTotal b L hLp
  have hK : 0 < K := coordinateTotal_pos b L hLp
  let delta : ℝ := (1/2)/K
  have hd : 0 < delta := div_pos (by norm_num) hK
  obtain ⟨C,hC,hdom⟩ := action_domination_exists L D hLs hLp
  have hnear (a b' : Fin (Module.finrank ℝ X)) : ∀ᶠ j in atTop,
      |L (b a) (b b')-A j (b a) (b b')| < delta := by
    have h := ((tendsto_const_nhds (x := L (b a) (b b'))).sub (hconv (b a) (b b'))).abs
    have hz : Tendsto (fun j => |L (b a) (b b')-A j (b a) (b b')|) atTop (𝓝 0) := by
      simpa only [sub_self,abs_zero] using h
    exact hz.eventually (gt_mem_nhds hd)
  have hall : ∀ᶠ j in atTop, ∀ a b' : Fin (Module.finrank ℝ X),
      |L (b a) (b b')-A j (b a) (b b')| < delta :=
    eventually_all.mpr (fun a => eventually_all.mpr (hnear a))
  refine ⟨2*C,by linarith,?_⟩
  filter_upwards [hall] with j hj
  intro x
  have hsmall := action_basis_bound b L hLp hLs (L-A j) delta hd.le
    (fun a b' => (hj a b').le) x
  have hid : delta*K=1/2 := div_mul_cancel₀ _ hK.ne'
  change L x x-A j x x ≤ delta*K*L x x at hsmall
  rw [hid] at hsmall
  have hcomparison : L x x ≤ 2*A j x x := by linarith
  exact (hdom x).trans (by
    have h := mul_le_mul_of_nonneg_left hcomparison (le_trans zero_le_one hC)
    simpa only [← mul_assoc,mul_comm C 2] using h)

/-- One positive constant controls every independent root, velocity
and raw common scalar along the tail of any original physical sequence. -/
theorem velocityRegularAction_sequence_coercive (hk : 0 < k) (Q : PhysicalSequence alpha) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ j in atTop, ∀ w : VelocityTrialInput k alpha,
      velocityInputSq w ≤ A*velocityRegularAction hk alpha
        ((Q.parameters j).u,(Q.parameters j).eta) w w := by
  have hp := (Q.model 0).positive
  have hconv (w y : VelocityTrialInput k alpha) : Tendsto
      (fun j => velocityRegularAction hk alpha ((Q.parameters j).u,(Q.parameters j).eta) w y)
      atTop (𝓝 (velocityRegularAction hk alpha (0,0) w y)) :=
    (velocityRegularAction_continuousAt hk hp.alpha_pos hp.alpha_lt w y).tendsto.comp
      (Q.u_zero.prodMk_nhds Q.eta_zero)
  obtain ⟨A,hA,hbound⟩ := positiveAction_eventual_domination (X := VelocityTrialInput k alpha)
    (fun j => velocityRegularAction hk alpha ((Q.parameters j).u,(Q.parameters j).eta))
    (velocityRegularAction hk alpha (0,0)) (velocityInputAction k alpha)
    (velocityRegularAction_symmetric hk (0,0))
    (velocityRegularAction_zero_positive hk hp.alpha_pos hp.alpha_lt) hconv
  exact ⟨A,hA,by simpa only [velocityInputAction_diagonal] using hbound⟩

theorem physicalSequenceScale_le_one (j : ℕ) : physicalSequenceScale j ≤ 1 := by
  unfold physicalSequenceScale
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(j:ℝ)+1)).mpr
  have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
  linarith

theorem PhysicalSequence.characteristic_weight_eventually (Q : PhysicalSequence alpha) :
    ∀ᶠ j in atTop, (1-alpha)*(Q.parameters j).eta ≤ (Q.parameters j).u := by
  have h := Q.eta_over_u_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [h] with j hj
  have heta := (div_lt_iff₀ (Q.model j).positive.u_pos).mp hj
  have hnonneg := mul_nonneg (Q.model j).positive.alpha_pos.le (Q.model j).positive.eta_pos.le
  nlinarith

/-- The all-field budget and regular weighted coercivity give a
uniform complete control estimate on one actual sequence. -/
theorem normalizedCentralControl_eventual_bound (hk : 0 < k) (Q : PhysicalSequence alpha)
    (hlower : ∀ j x (U : (Q.model j).geometry.Gauge (Q.model j).traceGeometry k),
      ((Q.model j).response k hk).root U=(Q.model j).normalizedRoot hk x →
      (Q.model j).normalizedLeadingMinimum hk U ≤
        (1+physicalSequenceScale j)*(((Q.parameters j).u/(Q.parameters j).epsilon)*
          ((Q.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ j in atTop,
      ∀ (x : PlanarState k alpha) (U : (Q.model j).geometry.Gauge (Q.model j).traceGeometry k),
        ((Q.model j).response k hk).root U=(Q.model j).normalizedRoot hk x →
        stateSq ((Q.model j).normalizedCentralVelocity hk x U)+
            ((Q.model j).normalizedRawCommonVelocity hk U)^2 ≤
          A*(((Q.parameters j).u/(Q.parameters j).epsilon)*
            ((Q.model j).response k hk).bare U U+stateSq x) := by
  obtain ⟨A,hA,hcoercive⟩ := velocityRegularAction_sequence_coercive hk Q
  refine ⟨2*A,by linarith,?_⟩
  filter_upwards [hcoercive,Q.characteristic_weight_eventually] with j hj heta
  intro x U hU
  let p := Q.parameters j
  let R := Q.model j
  let v := R.normalizedCentralVelocity hk x U
  let c := R.normalizedRawCommonVelocity hk U
  let E := (p.u/p.epsilon)*(R.response k hk).bare U U
  have hE : 0 ≤ E := mul_nonneg
    (div_nonneg R.positive.u_pos.le R.positive.epsilon_pos.le)
    (actionPositive_psd _ (R.response k hk).barePos U)
  have hX := stateSq_nonneg x
  have hA0 := le_trans zero_le_one hA
  have hregular := velocityRegularAction_le_leading hk R.positive heta x v c
  have hlead := hlower j x U hU
  rw [R.normalizedLeadingMinimum_eq_state hk x U hU] at hlead
  have hnorm := hj (x,v,c)
  have hcharge := mul_le_mul_of_nonneg_left hregular hA0
  have hsmall := mul_le_mul_of_nonneg_right (physicalSequenceScale_le_one j) (add_nonneg hE hX)
  have hpay := mul_le_mul_of_nonneg_left hsmall hA0
  change stateSq v+c^2 ≤ 2*A*(E+stateSq x)
  change velocityInputSq (x,v,c) ≤ A*velocityRegularAction hk alpha (p.u,p.eta) (x,v,c) (x,v,c) at hnorm
  dsimp only [velocityInputSq] at hnorm
  change p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c ≤
    (1+physicalSequenceScale j)*E+physicalSequenceScale j*stateSq x at hlead
  have hleadscaled := mul_le_mul_of_nonneg_left hlead hA0
  linarith only [hnorm,hcharge,hpay,hleadscaled,hX]

/-- Actual stationary energy cancellation now closes with a uniform
constant on the same tail. The raw common scalar remains controlled. -/
theorem normalizedMinimizer_eventual_uniform_bounds (hk : 0 < k)
    (C : PreparedPhysicalCaps (alpha := alpha) hk)
    (hlower : ∀ j x (U : (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k),
      ((C.sequence.model j).response k hk).root U=(C.sequence.model j).normalizedRoot hk x →
      (C.sequence.model j).normalizedLeadingMinimum hk U ≤
        (1+physicalSequenceScale j)*(((C.sequence.parameters j).u/(C.sequence.parameters j).epsilon)*
          ((C.sequence.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ j in atTop, ∀ x : PlanarState k alpha,
      (C.sequence.model j).normalizedMinimizerEnergy hk x ≤ B*stateSq x ∧
      stateSq ((C.sequence.model j).normalizedCentralVelocity hk x
        ((C.sequence.model j).normalizedMinimizer hk x))+
        ((C.sequence.model j).normalizedRawCommonVelocity hk
          ((C.sequence.model j).normalizedMinimizer hk x))^2 ≤ B*stateSq x := by
  obtain ⟨A,hA,hcontrol⟩ := normalizedCentralControl_eventual_bound hk C.sequence hlower
  obtain ⟨M,hM,hmixed⟩ := stationaryEnergy_state_mixed_bound C.V C.nonnegative
  let B : ℝ := max 1 (max (M*A+1) (A*(M*A+2)))
  refine ⟨B,le_max_left _ _,?_⟩
  filter_upwards [hcontrol] with j hj
  intro x
  let R := C.sequence.model j
  let E := R.normalizedMinimizerEnergy hk x
  let X := stateSq x
  let W := stateSq (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x))+
    (R.normalizedRawCommonVelocity hk (R.normalizedMinimizer hk x))^2
  have hE := R.normalizedMinimizerEnergy_nonnegative hk x
  have hX := stateSq_nonneg x
  have hA0 := le_trans zero_le_one hA
  have hM0 := le_trans zero_le_one hM
  have hc : W ≤ A*(E+X) := hj x (R.normalizedMinimizer hk x) (R.normalizedMinimizer_root hk x)
  have hq : E^2 ≤ (M*A)*X*(E+X) := by
    have hm := hmixed (C.sequence.parameters j) R hk (C.cap_le hk j) x
    have hcw : stateSq (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)) ≤ W :=
      le_add_of_nonneg_right (sq_nonneg _)
    calc
      _ ≤ M*X*stateSq (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)) := hm
      _ ≤ M*X*W := mul_le_mul_of_nonneg_left hcw (mul_nonneg hM0 hX)
      _ ≤ M*X*(A*(E+X)) := mul_le_mul_of_nonneg_left hc (mul_nonneg hM0 hX)
      _ = _ := by ring
  have he : E ≤ (M*A+1)*X := stationary_quadratic_absorption hE hX (mul_nonneg hM0 hA0) hq
  have hw : W ≤ (A*(M*A+2))*X := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_left he X) hA0
    linarith only [hc,h]
  constructor
  · exact he.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hX)
  · exact hw.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hX)

end RitzPk.Completion.Planar
