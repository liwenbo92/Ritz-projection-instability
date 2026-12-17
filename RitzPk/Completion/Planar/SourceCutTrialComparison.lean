import RitzPk.Completion.Planar.SourceCutTrialTaylor
import RitzPk.Completion.Planar.SourceLeadingPairing

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

/-- The genuine physical sharp trial and the same complete normalized
input in the leading cut. Constants precede zeta, epsilon and the model. -/
theorem normalizedVelocityTrial_sourceCut_uniform (hk : 0 < k)
    (strip : FullStripLift k) (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ (R : PhysicalModel alpha p) (he : p.epsilon ≤ 1/4)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
      ∀ x v : PlanarState k alpha, ∀ c : ℝ,
        |R.sourceCutField k (R.normalizedVelocityTrial hk strip he hsg x v c)-
          sourceLeadingMainCut hk p (x,v,c)| ≤
            p.epsilon*C*Real.sqrt (velocityInputSq (x,v,c)) := by
  obtain ⟨A,hA,hTaylor⟩ := velocityReceiverPolynomialCut_taylor_uniform hk strip alpha u eta
  obtain ⟨B,hB,hscale⟩ := velocityInputSq_shortScaleInv_bound (k := k) (alpha := alpha) u
  obtain ⟨D,hD,hderivative⟩ := stateLineDerivative_unit_bound
    ((physicalTrialEdgeTraceLinear hk alpha 0).comp (shortScaleInv u))
  let a : ℝ := |(u/eta)*(1-alpha)*(1-eta)|
  let C : ℝ := max 1 (A*B+2*a*D)
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have ha0 : 0 ≤ a := abs_nonneg _
  refine ⟨C,le_max_left _ _,?_⟩
  intro p hu heta R he hsg x v c
  let I : ℝ := velocityInputSq (x,v,c)
  let Iraw : ℝ := velocityInputSq (shortScaleInv p.u x,shortScaleInv p.u v,c)
  have hI : 0 ≤ I := velocityInputSq_nonnegative _
  have hIraw : 0 ≤ Iraw := velocityInputSq_nonnegative _
  have hs : Iraw ≤ B*I := by simpa only [Iraw,I,hu] using hscale x v c
  have hBB : B ≤ B^2 := by
    calc
      B = 1*B := by ring
      _ ≤ B*B := mul_le_mul_of_nonneg_right hB hB0
      _ = B^2 := by ring
  have hsqrt : Real.sqrt Iraw ≤ B*Real.sqrt I := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hB0 (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt hIraw,mul_pow,Real.sq_sqrt hI]
    exact hs.trans (mul_le_mul_of_nonneg_right hBB hI)
  have hT := hTaylor p hu heta R.positive he (shortScaleInv p.u x) (shortScaleInv p.u v) c
  have hT' : |velocityReceiverPolynomialCut hk strip R.positive
      (shortScaleInv p.u x) (shortScaleInv p.u v) c-
      velocityReceiverFirstOrderCut hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c| ≤
        p.epsilon*(A*B)*Real.sqrt I := by
    calc
      _ ≤ p.epsilon*A*Real.sqrt Iraw := hT
      _ ≤ p.epsilon*A*(B*Real.sqrt I) :=
        mul_le_mul_of_nonneg_left hsqrt (mul_nonneg R.positive.epsilon_pos.le hA0)
      _ = _ := by ring
  have hroot : Real.sqrt (stateSq x) ≤ Real.sqrt I :=
    Real.sqrt_le_sqrt (velocityInputSq_root_le (x,v,c))
  have hd := hderivative x 1 (by norm_num)
  have hd' : |lineValue (lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u x) 0)) 1| ≤
      D*Real.sqrt I := by
    have hd0 : |lineValue (lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv u x) 0)) 1| ≤
        D*Real.sqrt (stateSq x) := hd
    simpa only [hu] using hd0.trans (mul_le_mul_of_nonneg_left hroot hD0)
  have hden : 0 < 1-p.epsilon := by linarith only [he]
  have hfrac0 : 0 ≤ p.epsilon/(1-p.epsilon) := div_nonneg R.positive.epsilon_pos.le hden.le
  have hfrac : p.epsilon/(1-p.epsilon) ≤ 2*p.epsilon := by
    apply (div_le_iff₀ hden).mpr
    linarith only [mul_nonneg R.positive.epsilon_pos.le
      (show 0 ≤ 1-2*p.epsilon by linarith only [he])]
  have hform : velocityReceiverFirstOrderCut hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c-
      sourceLeadingMainCut hk p (x,v,c)=
        ((p.u/p.eta)*(1-alpha)*(1-p.eta))*(p.epsilon/(1-p.epsilon))*
          lineValue (lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u x) 0)) 1 := by
    rw [velocityReceiverFirstOrderCut_mismatch hk R.positive,
      sourceLeadingMainCut_apply,velocityPhysicalMismatchLinear_apply]
    ring
  have hF : |velocityReceiverFirstOrderCut hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c-
      sourceLeadingMainCut hk p (x,v,c)| ≤ p.epsilon*(2*a*D)*Real.sqrt I := by
    rw [hform,abs_mul,abs_mul,abs_of_nonneg hfrac0]
    have hfactor : |(p.u/p.eta)*(1-alpha)*(1-p.eta)|=a := by rw [hu,heta]
    rw [hfactor]
    calc
      _ ≤ (a*(2*p.epsilon))*(D*Real.sqrt I) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac ha0) hd'
          (abs_nonneg _) (mul_nonneg ha0 (mul_nonneg (by norm_num) R.positive.epsilon_pos.le))
      _ = _ := by ring
  rw [R.sourceCutField_velocityTrial hk strip he hsg x v c]
  calc
    _ ≤ |velocityReceiverPolynomialCut hk strip R.positive
          (shortScaleInv p.u x) (shortScaleInv p.u v) c-
          velocityReceiverFirstOrderCut hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c|+
        |velocityReceiverFirstOrderCut hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c-
          sourceLeadingMainCut hk p (x,v,c)| := abs_sub_le _ _ _
    _ ≤ p.epsilon*(A*B)*Real.sqrt I+p.epsilon*(2*a*D)*Real.sqrt I := add_le_add hT' hF
    _ = p.epsilon*(A*B+2*a*D)*Real.sqrt I := by ring
    _ ≤ p.epsilon*C*Real.sqrt I := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) R.positive.epsilon_pos.le) (Real.sqrt_nonneg _)

/-- Actual full minimizer, actual complete velocity and actual raw
common scalar. The auxiliary trial is only used inside the proof. -/
theorem sourceCut_currentControl_main_ordered (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : Positive alpha q)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧ delta ≤ q.epsilon ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha),
          (R.finiteReceiverCutRow hk x-sourceLeadingMainCut hk p
            (x,R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x),
              R.normalizedRawCommonVelocity hk (R.normalizedMinimizer hk x)))^2 ≤
              p.epsilon*C*R.normalizedCurrentControlSize hk x := by
  obtain ⟨A,hA,delta,hd,hd6,hdq,hactual⟩ :=
    sourceCut_currentControl_difference_ordered hk strip q hq hqsg
  obtain ⟨B,hB,htrial⟩ := normalizedVelocityTrial_sourceCut_uniform hk strip alpha q.u q.eta
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  refine ⟨2*(A+B^2),by linarith only [hA,sq_nonneg B],delta,hd,hd6,hdq,?_⟩
  intro p R hsg hu heta hzeta heps he x
  let v := R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)
  let c := R.normalizedRawCommonVelocity hk (R.normalizedMinimizer hk x)
  let T := R.normalizedCurrentControlTrial hk strip he hsg x
  let Q := R.normalizedCurrentControlSize hk x
  let I := velocityInputSq (x,v,c)
  let a := R.finiteReceiverCutRow hk x-R.sourceCutField k T
  let b := R.sourceCutField k T-sourceLeadingMainCut hk p (x,v,c)
  have hQ : 0 ≤ Q := R.normalizedCurrentControlSize_nonnegative hk x
  have hI : 0 ≤ I := velocityInputSq_nonnegative _
  have hIQ : I ≤ Q := le_add_of_nonneg_right (R.normalizedMinimizerEnergy_nonnegative hk x)
  have ha : a^2 ≤ p.epsilon*A*Q := hactual p R hsg hu heta hzeta heps he x
  have hb : |b| ≤ p.epsilon*B*Real.sqrt I := htrial p hu heta R he hsg x v c
  have hb2 : b^2 ≤ p.epsilon^2*B^2*I := by
    have hh := (sq_le_sq₀ (abs_nonneg b)
      (mul_nonneg (mul_nonneg R.positive.epsilon_pos.le hB0) (Real.sqrt_nonneg I))).mpr hb
    simpa only [sq_abs,mul_pow,Real.sq_sqrt hI] using hh
  have he2 : p.epsilon^2 ≤ p.epsilon := by
    rw [sq]
    exact mul_le_of_le_one_right R.positive.epsilon_pos.le (by linarith only [he])
  have hb' : b^2 ≤ p.epsilon*B^2*Q := by
    calc
      _ ≤ p.epsilon^2*B^2*I := hb2
      _ ≤ p.epsilon^2*B^2*Q :=
        mul_le_mul_of_nonneg_left hIQ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ p.epsilon*B^2*Q := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he2 (mul_nonneg (sq_nonneg B) hQ)
  change (R.finiteReceiverCutRow hk x-sourceLeadingMainCut hk p (x,v,c))^2 ≤ _
  have hid : R.finiteReceiverCutRow hk x-sourceLeadingMainCut hk p (x,v,c)=a+b := by
    dsimp [a,b]
    ring
  rw [hid]
  calc
    _ ≤ 2*(a^2+b^2) := by linarith only [sq_nonneg (a-b)]
    _ ≤ 2*(p.epsilon*A*Q+p.epsilon*B^2*Q) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hb') (by norm_num)
    _ = _ := by ring

/-- Geometry-only final-width radius for the actual scalar cut.  The
actual control-size factor stays present and is not supplied as a new
boundedness premise. -/
theorem sourceCut_currentControl_main_final_threshold (hk : 0 < k)
    (strip : FullStripLift k) (u eta zeta tau : ℝ) (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=u → p.eta=eta → p.zeta=zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha),
          |R.finiteReceiverCutRow hk x-sourceLeadingMainCut hk p
            (x,R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x),
              R.normalizedRawCommonVelocity hk (R.normalizedMinimizer hk x))| ≤
              tau*Real.sqrt (R.normalizedCurrentControlSize hk x) := by
  classical
  by_cases hex : ∃ q : Parameters, q.u=u ∧ q.eta=eta ∧ q.zeta=zeta ∧
      Positive alpha q ∧ FullSigns alpha q.u q.eta q.zeta q.epsilon
  · obtain ⟨q,hqu,hqeta,hqzeta,hq,hqsg⟩ := hex
    obtain ⟨C,hC,delta,hd,hd6,hdq,hbound⟩ :=
      sourceCut_currentControl_main_ordered hk strip q hq hqsg
    have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
    refine ⟨min delta (tau^2/C),lt_min hd (div_pos (sq_pos_of_pos htau) hC0),
      (min_le_left _ _).trans hd6,?_⟩
    intro p R hsg hpu hpeta hpzeta heps he x
    have hwidth : p.epsilon < delta := heps.trans_le (min_le_left _ _)
    have hpay : p.epsilon*C ≤ tau^2 :=
      ((lt_div_iff₀ hC0).mp (heps.trans_le (min_le_right _ _))).le
    apply abs_le_of_sq_le_sq _ (mul_nonneg htau.le (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt (R.normalizedCurrentControlSize_nonnegative hk x)]
    exact (hbound p R hsg (hpu.trans hqu.symm) (hpeta.trans hqeta.symm)
      (hpzeta.trans hqzeta.symm) hwidth he x).trans
        (mul_le_mul_of_nonneg_right hpay (R.normalizedCurrentControlSize_nonnegative hk x))
  · refine ⟨1/6,by norm_num,le_rfl,?_⟩
    intro p R hsg hpu hpeta hpzeta
    exact (hex ⟨p,hpu,hpeta,hpzeta,R.positive,hsg⟩).elim

end RitzPk.Completion.Planar
