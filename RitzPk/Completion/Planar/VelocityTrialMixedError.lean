import RitzPk.Completion.Core.RelativeBilinearBounds
import RitzPk.Completion.Planar.VelocityLowerBound
import RitzPk.Completion.Planar.VelocityTrialLinear

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

private theorem trial_two_sided_bound {E M Q I A B D N u eps C : ℝ}
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (hu : 0 ≤ u)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hAC : A ≤ C) (hKC : B*(N+A+u*D) ≤ C)
    (hQ : Q ≤ D*I) (hM : M ≤ N*I) (hup : E ≤ M+A*eps*I)
    (hlow : M ≤ (1+eps*B)*E+eps*B*u*Q) :
    |E-M| ≤ eps*C*I := by
  have hpay := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 hA) hI
  have hE : E ≤ (N+A)*I := by linarith only [hpay,hM,hup]
  have hepay := mul_le_mul_of_nonneg_left hE (mul_nonneg he hB)
  have hqpay := mul_le_mul_of_nonneg_left hQ (mul_nonneg (mul_nonneg he hB) hu)
  have hcpay := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKC he) hI
  have hapay := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAC he) hI
  exact abs_le.mpr ⟨by linarith only [hlow,hepay,hqpay,hcpay],by linarith only [hup,hapay]⟩

theorem normalizedVelocityTrial_quadratic_error_ordered (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : Positive alpha q)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧ delta ≤ q.epsilon ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (w : VelocityTrialInput k alpha),
          |R.normalizedVelocityTrialAction hk strip he hsg w w-
            normalizedVelocityLeadingAction hk p w w| ≤
              p.epsilon*C*velocityInputSq w := by
  obtain ⟨A,hA,hupper⟩ :=
    normalizedVelocityTrial_bare_ordered_upper hk strip q hq.epsilon_pos hqsg
  obtain ⟨B,hB,delta,hd,hd6,hlower⟩ := sourceMidpoint_physical_bare_uniform_lower hk hq
  obtain ⟨D,hD,hroot⟩ := normalizedRootTrace_stateSq_bound (alpha := alpha) hk q.u
  obtain ⟨N,hN,hleading⟩ := normalizedVelocityLeadingAction_uniform_bound hk alpha q.u q.eta
  let K : ℝ := B*(N+A+q.u*D)
  let C : ℝ := 1+A+K
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hN0 : 0 ≤ N := le_trans zero_le_one hN
  have hK0 : 0 ≤ K := mul_nonneg hB0 (add_nonneg (add_nonneg hN0 hA0)
    (mul_nonneg hq.u_pos.le hD0))
  have hAC : A ≤ C := by dsimp [C]; linarith
  have hKC : K ≤ C := by dsimp [C]; linarith
  refine ⟨C,by dsimp [C]; linarith,min delta q.epsilon,lt_min hd hq.epsilon_pos,
    (min_le_left _ _).trans hd6,min_le_right _ _,?_⟩
  intro p R hsg hu heta hzeta heps he w
  let T := R.normalizedVelocityTrial hk strip he hsg w.1 w.2.1 w.2.2
  let E := R.normalizedVelocityTrialAction hk strip he hsg w w
  let M := normalizedVelocityLeadingAction hk p w w
  let I := velocityInputSq w
  let Q := ∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk T e)
  have hI0 : 0 ≤ I := velocityInputSq_nonnegative w
  have hp1 : p.epsilon ≤ 1 := by linarith [R.positive.epsilon_lt]
  have hQ : Q ≤ D*I := by
    have hr : Q ≤ D*stateSq w.1 := by
      simpa only [Q,T,R.retainedRootTrace_normalizedRoot hk w.1 _
        (R.normalizedVelocityTrial_root hk strip he hsg w.1 w.2.1 w.2.2),hu]
        using hroot w.1
    exact hr.trans (mul_le_mul_of_nonneg_left (velocityInputSq_root_le w) hD0)
  have hup : E ≤ M+A*p.epsilon*I := by
    have h := hupper p R hsg hu heta hzeta
      (heps.trans_le (min_le_right _ _)) he w.1 w.2.1 w.2.2
    simpa only [E,M,PhysicalModel.normalizedVelocityTrialAction_apply,
      normalizedVelocityLeadingAction_diagonal hk p R.positive] using h
  have hM : M ≤ N*I := hleading p hu heta w
  have hlow := mul_le_mul_of_nonneg_left
    (hlower p hu heta R (heps.trans_le (min_le_left _ _)).le T) R.positive.u_pos.le
  have hmid : p.u*(∑ e : Fin 4, collarMinimumEnergy hk (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) (R.retainedRootTrace hk T e)
        (R.retainedRawCentralVelocity hk T e))=M := by
    change R.normalizedLeadingMinimum hk T=M
    rw [R.normalizedVelocityTrial_leading]
    exact (normalizedVelocityLeadingAction_diagonal hk p R.positive w).symm
  rw [hmid] at hlow
  have heq : p.u*((1+p.epsilon*B)*((R.response k hk).bare T T/p.epsilon)+
      p.epsilon*B*Q)=(1+p.epsilon*B)*E+p.epsilon*B*p.u*Q := by
    dsimp only [E,T]
    rw [R.normalizedVelocityTrialAction_apply]
    ring
  change M ≤ p.u*((1+p.epsilon*B)*((R.response k hk).bare T T/p.epsilon)+
      p.epsilon*B*Q) at hlow
  rw [heq,hu] at hlow
  exact trial_two_sided_bound R.positive.epsilon_pos.le hp1 hq.u_pos.le hA0 hB0 hI0
    hAC hKC hQ hM hup hlow

/-- Both fields are the actual linear full-frame trials. In particular
the eight receiver-cell cross terms are included in the left side. -/
theorem normalizedVelocityTrial_mixed_error_ordered (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : Positive alpha q)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧ delta ≤ q.epsilon ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (w z : VelocityTrialInput k alpha),
          |R.normalizedVelocityTrialAction hk strip he hsg w z-
            normalizedVelocityLeadingAction hk p w z| ≤
              3*(p.epsilon*C)*Real.sqrt (velocityInputSq w)*Real.sqrt (velocityInputSq z) := by
  obtain ⟨C,hC,delta,hd,hd6,hdq,hquad⟩ :=
    normalizedVelocityTrial_quadratic_error_ordered hk strip q hq hqsg
  refine ⟨C,hC,delta,hd,hd6,hdq,?_⟩
  intro p R hsg hu heta hzeta heps he w z
  let S := velocityInputAction k alpha
  let D := R.normalizedVelocityTrialAction hk strip he hsg-normalizedVelocityLeadingAction hk p
  have hDs : actionSymmetric D := by
    intro a b
    change R.normalizedVelocityTrialAction hk strip he hsg a b-
      normalizedVelocityLeadingAction hk p a b=
      R.normalizedVelocityTrialAction hk strip he hsg b a-
      normalizedVelocityLeadingAction hk p b a
    rw [R.normalizedVelocityTrialAction_symmetric hk strip he hsg a b,
      normalizedVelocityLeadingAction_symmetric hk p a b]
  have hb (a : VelocityTrialInput k alpha) : |D a a| ≤ (p.epsilon*C)*S a a := by
    simpa only [D,S,LinearMap.sub_apply,velocityInputAction_diagonal] using
      hquad p R hsg hu heta hzeta heps he a
  have h := relativeAction_mixed_bound S D velocityInputAction_symmetric
    (actionPositive_psd S velocityInputAction_positive) hDs (p.epsilon*C)
    (mul_nonneg R.positive.epsilon_pos.le (le_trans zero_le_one hC))
    (fun a => (abs_le.mp (hb a)).1) (fun a => (abs_le.mp (hb a)).2) w z
  simpa only [D,S,LinearMap.sub_apply,velocityInputAction_diagonal] using h

end RitzPk.Completion.Planar
