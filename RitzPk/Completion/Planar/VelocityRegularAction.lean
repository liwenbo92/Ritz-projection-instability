import RitzPk.Completion.Planar.LegalVelocityLeading

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def velocityRootBlock (k : ℕ) (alpha : ℝ) (e : Fin 4) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (stateBlockLinear k alpha e).comp velocityInputRoot

def velocityControlBlock (k : ℕ) (alpha : ℝ) (e : Fin 4) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (stateBlockLinear k alpha e).comp velocityInputVelocity

def velocityFMismatchLinear (hk : 0 < k) (alpha eta : ℝ) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  velocityControlBlock k alpha 0+(lineConstantLinear k).comp velocityInputCommon+
    (lineEulerLinear hk).comp (velocityRootBlock k alpha 0)-
      physicalTrialCenter alpha eta • (lineDerivativeLinear k).comp (velocityRootBlock k alpha 0)

def velocityLongMismatchLinear (hk : 0 < k) (alpha a : ℝ)
    (X V : VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  V+(lineConstantLinear k).comp
    ((lineEval k 0).comp (velocityControlBlock k alpha 0)+velocityInputCommon)+
      (lineEulerLinear hk).comp X-a • (lineDerivativeLinear k).comp X

def velocityScaledShortMismatchLinear (hk : 0 < k) (alpha : ℝ) (z : ℝ × ℝ) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  Real.sqrt z.1 •
    ((trialShortAffineLinear hk alpha).comp velocityInputVelocity+
      (lineConstantLinear k).comp velocityInputCommon+
      (lineEulerLinear hk).comp ((trialShortAffineLinear hk alpha).comp velocityInputRoot)-
      trialExtendedAB alpha z • (lineDerivativeLinear k).comp
        ((trialShortAffineLinear hk alpha).comp velocityInputRoot))+
    (velocityControlBlock k alpha 3+(lineEulerLinear hk).comp (velocityRootBlock k alpha 3)-
      trialExtendedAB alpha z • (lineDerivativeLinear k).comp (velocityRootBlock k alpha 3))

def velocityRegularAction (hk : 0 < k) (alpha : ℝ) (z : ℝ × ℝ) :
    RealAction (VelocityTrialInput k alpha) :=
  pullAction (X := VelocityTrialInput k alpha) (trialStateCoefficientAction k alpha) (velocityInputRoot (k := k) (alpha := alpha))+
    pullAction (X := VelocityTrialInput k alpha) (stripAction k) (velocityFMismatchLinear hk alpha z.2)+
    (trialExtendedLU z/trialExtendedN alpha z) • pullAction (X := VelocityTrialInput k alpha) (stripAction k)
      (velocityLongMismatchLinear hk alpha (trialExtendedAU alpha z)
        (velocityRootBlock k alpha 2) (velocityControlBlock k alpha 2))+
    (10*(1-z.1)/(9*physicalLongHeightFactor alpha z.2)) • pullAction (X := VelocityTrialInput k alpha) (stripAction k)
      (velocityLongMismatchLinear hk alpha (trialExtendedAV alpha z)
        (velocityRootBlock k alpha 2-velocityRootBlock k alpha 1)
        (velocityControlBlock k alpha 2-velocityControlBlock k alpha 1))+
    (trialExtendedHB alpha z)⁻¹ • pullAction (X := VelocityTrialInput k alpha) (stripAction k)
      (velocityScaledShortMismatchLinear hk alpha z)

theorem velocityRegularAction_symmetric (hk : 0 < k) (z : ℝ × ℝ) :
    actionSymmetric (velocityRegularAction hk alpha z) := by
  intro w y
  simp only [velocityRegularAction,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    pullAction_apply]
  repeat' apply congrArg₂ (· + ·)
  · apply trialStateCoefficientAction_symmetric
  · apply stripAction_symmetric
  all_goals
    apply congrArg₂ (· * ·) rfl
    apply stripAction_symmetric

theorem velocityRegularAction_diagonal (hk : 0 < k) (z : ℝ × ℝ)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityRegularAction hk alpha z (x,v,c) (x,v,c)=stateSq x+
      stripPair k (velocityFMismatchLinear hk alpha z.2 (x,v,c))
        (velocityFMismatchLinear hk alpha z.2 (x,v,c))+
      (trialExtendedLU z/trialExtendedN alpha z)*stripPair k
        (velocityLongMismatch hk (trialExtendedAU alpha z) v.1.val x.2.2.1.val v.2.2.1.val c)
        (velocityLongMismatch hk (trialExtendedAU alpha z) v.1.val x.2.2.1.val v.2.2.1.val c)+
      (10*(1-z.1)/(9*physicalLongHeightFactor alpha z.2))*stripPair k
        (velocityLongMismatch hk (trialExtendedAV alpha z) v.1.val
          (x.2.2.1.val-x.2.1.val) (v.2.2.1.val-v.2.1.val) c)
        (velocityLongMismatch hk (trialExtendedAV alpha z) v.1.val
          (x.2.2.1.val-x.2.1.val) (v.2.2.1.val-v.2.1.val) c)+
      (trialExtendedHB alpha z)⁻¹*stripPair k
        (Real.sqrt z.1 • velocityShortRegularMismatch hk (trialExtendedAB alpha z) x v c+
          velocityShortBubbleMismatch hk (trialExtendedAB alpha z) x v)
        (Real.sqrt z.1 • velocityShortRegularMismatch hk (trialExtendedAB alpha z) x v c+
          velocityShortBubbleMismatch hk (trialExtendedAB alpha z) x v) := by
  simp only [velocityRegularAction,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    pullAction_apply,trialStateCoefficientAction_diagonal,stripAction_apply]
  rfl

set_option maxHeartbeats 500000 in
/-- The full singular-limit action is positive on the entire input.
The common constant is recovered at the original F anchor. -/
theorem velocityRegularAction_zero_positive (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) :
    actionPositive (velocityRegularAction hk alpha (0,0)) := by
  intro w hw
  rcases w with ⟨x,v,c⟩
  have hweights := planar_coefficients alpha ha ha'
  have hB : 0 < (1-alpha)⁻¹ := inv_pos.mpr (by linarith)
  have hweightU : trialExtendedLU (0,0)/trialExtendedN alpha (0,0)=planarA alpha := by
    norm_num [trialExtendedLU,trialExtendedR,trialExtendedN,RitzPk.PlanarGeometry.s,planarA]
    field_simp [ha.ne']
  have hweightV : 10*(1-(0:ℝ))/(9*physicalLongHeightFactor alpha 0)=planarB alpha := by
    simp [physicalLongHeightFactor,planarB]
  have hroot : stateSq x ≤ velocityRegularAction hk alpha (0,0) (x,v,c) (x,v,c) := by
    rw [velocityRegularAction_diagonal,hweightU,hweightV]
    have hF := stripPair_nonneg hk (velocityFMismatchLinear hk alpha 0 (x,v,c))
    have hU := mul_nonneg hweights.1.le (stripPair_nonneg hk
      (velocityLongMismatch hk (trialExtendedAU alpha (0,0)) v.1.val x.2.2.1.val v.2.2.1.val c))
    have hV := mul_nonneg hweights.2.1.le (stripPair_nonneg hk
      (velocityLongMismatch hk (trialExtendedAV alpha (0,0)) v.1.val
        (x.2.2.1.val-x.2.1.val) (v.2.2.1.val-v.2.1.val) c))
    have hH : 0 ≤ (trialExtendedHB alpha (0,0))⁻¹*stripPair k
        (Real.sqrt (0:ℝ) • velocityShortRegularMismatch hk (trialExtendedAB alpha (0,0)) x v c+
          velocityShortBubbleMismatch hk (trialExtendedAB alpha (0,0)) x v)
        (Real.sqrt (0:ℝ) • velocityShortRegularMismatch hk (trialExtendedAB alpha (0,0)) x v c+
          velocityShortBubbleMismatch hk (trialExtendedAB alpha (0,0)) x v) := by
      apply mul_nonneg _ (stripPair_nonneg hk _)
      simpa only [trialExtendedHB,mul_zero,sub_zero,mul_one] using hB.le
    exact ((((le_add_of_nonneg_right hF).trans (le_add_of_nonneg_right hU)).trans
      (le_add_of_nonneg_right hV)).trans (le_add_of_nonneg_right hH))
  by_contra h
  have hzero : velocityRegularAction hk alpha (0,0) (x,v,c) (x,v,c)=0 :=
    le_antisymm (le_of_not_gt h) ((stateSq_nonneg x).trans hroot)
  have hx : x=0 := by
    by_contra hx
    have hpos := stateSq_positive x hx
    exact (hpos.trans_le hroot).ne hzero.symm
  subst x
  have hEuler0 : lineEuler hk (0 : totalDegreeSpace 1 k)=0 := (lineEulerLinear hk).map_zero
  have hDerivative0 : lineDerivative (0 : totalDegreeSpace 1 k)=0 := (lineDerivativeLinear k).map_zero
  have hdiag : velocityRegularAction hk alpha (0,0) (0,v,c) (0,v,c)=
      stripPair k (v.1.val+lineConstant k c) (v.1.val+lineConstant k c)+
      planarA alpha*stripPair k (v.2.2.1.val+lineConstant k (lineValue v.1.val 0+c))
        (v.2.2.1.val+lineConstant k (lineValue v.1.val 0+c))+
      planarB alpha*stripPair k (v.2.2.1.val-v.2.1.val+lineConstant k (lineValue v.1.val 0+c))
        (v.2.2.1.val-v.2.1.val+lineConstant k (lineValue v.1.val 0+c))+
      (1-alpha)⁻¹*stripPair k v.2.2.2.val v.2.2.2.val := by
    rw [velocityRegularAction_diagonal,hweightU,hweightV]
    simp [velocityFMismatchLinear,velocityRootBlock,velocityControlBlock,
      velocityInputRoot,velocityInputVelocity,velocityInputCommon,
      velocityLongMismatch,velocityShortBubbleMismatch,trialExtendedHB,stateSq,
      stateBlockLinear,hEuler0,hDerivative0]
    rfl
  rw [hdiag] at hzero
  have nF := stripPair_nonneg hk (v.1.val+lineConstant k c)
  have nU := stripPair_nonneg hk (v.2.2.1.val+lineConstant k (lineValue v.1.val 0+c))
  have nV := stripPair_nonneg hk (v.2.2.1.val-v.2.1.val+lineConstant k (lineValue v.1.val 0+c))
  have nH := stripPair_nonneg hk v.2.2.2.val
  have nFU := add_nonneg nF (mul_nonneg hweights.1.le nU)
  have nFUV := add_nonneg nFU (mul_nonneg hweights.2.1.le nV)
  obtain ⟨eFUV,eH⟩ := (add_eq_zero_iff_of_nonneg nFUV (mul_nonneg hB.le nH)).mp hzero
  obtain ⟨eFU,eV⟩ := (add_eq_zero_iff_of_nonneg nFU (mul_nonneg hweights.2.1.le nV)).mp eFUV
  obtain ⟨eF,eU⟩ := (add_eq_zero_iff_of_nonneg nF (mul_nonneg hweights.1.le nU)).mp eFU
  have hF := (stripPair_eq_zero_iff hk _).mp eF
  have hc : c=0 := by
    have hvalue := congrArg (fun q : totalDegreeSpace 1 k => lineValue q alpha) hF
    change lineValue v.1.val alpha+c=0 at hvalue
    rwa [show lineValue v.1.val alpha = 0 from v.1.property, zero_add] at hvalue
  have hz : lineConstant k 0 = 0 := rfl
  have evF : v.1.val=0 := by simpa only [hc,hz,add_zero] using hF
  have evC : v.2.2.1.val=0 := by
    have hpoly := (stripPair_eq_zero_iff hk _).mp ((mul_eq_zero.mp eU).resolve_left hweights.1.ne')
    simpa only [evF,hc,lineValue_zero,add_zero,hz] using hpoly
  have evQ : v.2.1.val=0 := by
    have hpoly := (stripPair_eq_zero_iff hk _).mp ((mul_eq_zero.mp eV).resolve_left hweights.2.1.ne')
    simpa only [evF,evC,hc,lineValue_zero,add_zero,hz,zero_sub,neg_eq_zero] using hpoly
  have evH : v.2.2.2.val=0 := (stripPair_eq_zero_iff hk _).mp ((mul_eq_zero.mp eH).resolve_left hB.ne')
  have hv : v=0 := Prod.ext (Subtype.ext evF)
    (Prod.ext (Subtype.ext evQ) (Prod.ext (Subtype.ext evC) (Subtype.ext evH)))
  exact hw (Prod.ext rfl (Prod.ext hv hc))

set_option maxHeartbeats 300000 in
private theorem velocityRegularAction_continuousAt_diag (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (x v : PlanarState k alpha) (c : ℝ) :
    ContinuousAt (fun z => velocityRegularAction hk alpha z (x,v,c) (x,v,c)) (0,0) := by
  have hL : Continuous trialExtendedLU := by
    unfold trialExtendedLU trialExtendedR RitzPk.PlanarGeometry.s
    fun_prop
  have hN : Continuous (trialExtendedN alpha) := by
    unfold trialExtendedN trialExtendedR RitzPk.PlanarGeometry.s
    fun_prop
  have hM : Continuous (fun z : ℝ × ℝ => physicalLongHeightFactor alpha z.2) := by
    unfold physicalLongHeightFactor
    fun_prop
  have hB : Continuous (trialExtendedHB alpha) := by unfold trialExtendedHB; fun_prop
  have hU : Continuous (fun z : ℝ × ℝ => 1-z.1) := by fun_prop
  have hL0 : trialExtendedLU (0,0) ≠ 0 := by
    norm_num [trialExtendedLU,trialExtendedR,RitzPk.PlanarGeometry.s]
  have hN0 : trialExtendedN alpha (0,0) ≠ 0 := by simpa [trialExtendedN] using ha.ne'
  have hM0 : physicalLongHeightFactor alpha 0 ≠ 0 := by
    simpa [physicalLongHeightFactor] using (sub_pos.mpr ha').ne'
  have hB0 : trialExtendedHB alpha (0,0) ≠ 0 := by
    simpa [trialExtendedHB] using (show (0:ℝ)<1-alpha by linarith).ne'
  have hAU : ContinuousAt (trialExtendedAU alpha) (0,0) := by
    unfold trialExtendedAU
    refine ContinuousAt.div ?_ hL.continuousAt hL0
    unfold trialExtendedR physicalTrialCenter RitzPk.PlanarGeometry.s
    fun_prop
  have hAV : ContinuousAt (trialExtendedAV alpha) (0,0) := by
    unfold trialExtendedAV
    refine ContinuousAt.div ?_ (continuousAt_const.mul hU.continuousAt) (by norm_num)
    fun_prop
  have hAB : ContinuousAt (trialExtendedAB alpha) (0,0) := by
    unfold trialExtendedAB
    fun_prop
  have hpair (A : RealAction (totalDegreeSpace 1 k)) (q : ℝ × ℝ → totalDegreeSpace 1 k)
      (hq : ContinuousAt q (0,0)) : ContinuousAt (fun z => A (q z) (q z)) (0,0) := by
    letI : FiniteDimensional ℝ (totalDegreeSpace 1 k) := totalDegreeSpace_finiteDimensional 1 k
    letI : IsModuleTopology ℝ (totalDegreeSpace 1 k) := isModuleTopologyOfFiniteDimensional
    exact (IsModuleTopology.continuous_bilinear_of_finite_left A).continuousAt.comp₂ hq hq
  simp only [velocityRegularAction_diagonal,← stripAction_apply]
  refine ContinuousAt.add (ContinuousAt.add
    (ContinuousAt.add (ContinuousAt.add continuousAt_const ?_) ?_) ?_) ?_
  · apply hpair
    have hcenter : Continuous (fun z : ℝ × ℝ => physicalTrialCenter alpha z.2) := by
      unfold physicalTrialCenter
      fun_prop
    simp only [velocityFMismatchLinear,LinearMap.sub_apply,LinearMap.smul_apply]
    exact continuousAt_const.sub (hcenter.continuousAt.smul continuousAt_const)
  · apply ContinuousAt.mul
    · exact hL.continuousAt.div hN.continuousAt hN0
    apply hpair
    unfold velocityLongMismatch
    fun_prop
  · apply ContinuousAt.mul
    · exact (continuousAt_const.mul hU.continuousAt).div
        (continuousAt_const.mul hM.continuousAt) (mul_ne_zero (by norm_num) hM0)
    apply hpair
    unfold velocityLongMismatch
    fun_prop
  · apply ContinuousAt.mul
    · exact hB.continuousAt.inv₀ hB0
    apply hpair
    unfold velocityShortRegularMismatch velocityShortBubbleMismatch
    fun_prop

/-- Scalar matrix-entry continuity; no norm on the ambient function
space of polynomials is introduced. -/
theorem velocityRegularAction_continuousAt (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (w y : VelocityTrialInput k alpha) :
    ContinuousAt (fun z => velocityRegularAction hk alpha z w y) (0,0) := by
  have h (t : VelocityTrialInput k alpha) :
      ContinuousAt (fun z => velocityRegularAction hk alpha z t t) (0,0) :=
    velocityRegularAction_continuousAt_diag hk ha ha' t.1 t.2.1 t.2.2
  have he (z : ℝ × ℝ) := action_polarization (X := VelocityTrialInput k alpha)
    (velocityRegularAction hk alpha z) (velocityRegularAction_symmetric hk z) w y
  simp_rw [he]
  exact ((h (w+y)).sub (h (w-y))).div_const 4

private theorem velocity_regular_le_sum {f fa u ua v va b ba d x : ℝ}
    (h : f ≤ d) (hF : 0 ≤ fa) (hU : 0 ≤ ua) (hV : 0 ≤ va) (hB : 0 ≤ ba) :
    x + f + u + v + b ≤ x + (fa + d + ua + u + va + v + ba + b) := by linarith

/-- The regular action is controlled by the actual normalized leading
minimum when the characteristic penalty has coefficient at least one. -/
theorem velocityRegularAction_le_leading (hk : 0 < k) (hp : Positive alpha p)
    (heta : (1-alpha)*p.eta ≤ p.u) (x v : PlanarState k alpha) (c : ℝ) :
    velocityRegularAction hk alpha (p.u,p.eta) (x,v,c) (x,v,c) ≤
      stateSq x+p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c := by
  have hF : velocityFMismatchLinear hk alpha p.eta (x,v,c)=
      velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 0 := by
    rw [velocityPhysicalMismatch,physicalEdgeCenter_formula hp]
    rfl
  have hweight : 1 ≤ p.u/physicalEdgeHeight alpha p.u p.eta 0 := by
    apply (le_div_iff₀ (physicalEdgeHeight_positive hp 0)).mpr
    simpa only [one_mul,physicalEdgeHeight_formula hp,Matrix.cons_val_zero] using heta
  have hpenalty := mul_le_mul_of_nonneg_right hweight
    (stripPair_nonneg hk (velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 0))
  have hFroot := mul_nonneg (mul_nonneg hp.u_pos.le (physicalEdgeHeight_positive hp 0).le)
    (lineL2_nonneg (lineDerivative x.1.val))
  have hUroot := mul_nonneg (mul_nonneg hp.u_pos.le (physicalEdgeHeight_positive hp 1).le)
    (lineL2_nonneg (lineDerivative x.2.2.1.val))
  have hVroot := mul_nonneg (mul_nonneg hp.u_pos.le (physicalEdgeHeight_positive hp 2).le)
    (lineL2_nonneg (lineDerivative (x.2.2.1.val-x.2.1.val)))
  have hHroot := mul_nonneg (physicalEdgeHeight_positive hp 3).le
    (lineL2_nonneg (Real.sqrt p.u • lineDerivative (trialShortAffine hk x)+lineDerivative x.2.2.2.val))
  rw [velocityRegularAction_diagonal,hF,normalizedVelocityLeading_formula hk hp,
    physical_normal_weight_U hp,physical_normal_weight_V hp]
  simp only [physicalEdgeHeight_formula hp,physicalEdgeCenter_formula hp,
    trialExtendedR,trialExtendedN,trialExtendedLU,trialExtendedAU,trialExtendedAV,
    trialExtendedAB,trialExtendedHB,one_mul] at hFroot hUroot hVroot hHroot hpenalty ⊢
  exact velocity_regular_le_sum hpenalty hFroot hUroot hVroot hHroot

end RitzPk.Completion.Planar
