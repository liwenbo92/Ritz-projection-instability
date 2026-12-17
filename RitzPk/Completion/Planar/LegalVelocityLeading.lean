import RitzPk.Completion.Planar.VelocityLeadingFormula

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem legalVelocity_physical_F_mismatch (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (hv : LegalVelocity hk x v) :
    velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) 0 0=
      -((1-alpha)*p.eta) • lineDerivative x.1.val := by
  change v.1.val+lineConstant k 0+lineEuler hk x.1.val-
    physicalEdgeCenter alpha p.u p.eta 0 • lineDerivative x.1.val=_
  rw [physicalEdgeCenter_formula hp]
  change v.1.val+0+lineEuler hk x.1.val-
    (alpha+(1-alpha)*p.eta) • lineDerivative x.1.val=_
  rw [show v.1.val=characteristicVelocity hk alpha x.1.val from hv]
  unfold characteristicVelocity
  module

theorem legalVelocity_physical_F_penalty (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (hv : LegalVelocity hk x v) :
    (p.u/physicalEdgeHeight alpha p.u p.eta 0)*stripPair k
      (velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) 0 0)
      (velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) 0 0)=
    p.u*(1-alpha)*p.eta*stripPair k (lineDerivative x.1.val) (lineDerivative x.1.val) := by
  rw [legalVelocity_physical_F_mismatch hk hp x v hv,physicalEdgeHeight_formula hp]
  simp only [Matrix.cons_val_zero,← stripAction_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have hd : 1-alpha ≠ 0 := (show 0 < 1-alpha by linarith [hp.alpha_lt]).ne'
  field_simp [hd,hp.eta_pos.ne'] <;> ring

def legalVelocityExtendedCost (hk : 0 < k) (alpha : ℝ) (z : ℝ × ℝ)
    (x v : PlanarState k alpha) : ℝ :=
  (z.1*(1-alpha)*z.2)*(lineL2Pair (lineDerivative x.1.val) (lineDerivative x.1.val)+
    stripPair k (lineDerivative x.1.val) (lineDerivative x.1.val))+
  (z.1*(z.1*trialExtendedN alpha z/trialExtendedLU z))*
    lineL2Pair (lineDerivative x.2.2.1.val) (lineDerivative x.2.2.1.val)+
  (trialExtendedLU z/trialExtendedN alpha z)*stripPair k
    (velocityLongMismatch hk (trialExtendedAU alpha z) v.1.val x.2.2.1.val v.2.2.1.val 0)
    (velocityLongMismatch hk (trialExtendedAU alpha z) v.1.val x.2.2.1.val v.2.2.1.val 0)+
  (z.1*(9*z.1*physicalLongHeightFactor alpha z.2/(10*(1-z.1))))*
    lineL2Pair (lineDerivative (x.2.2.1.val-x.2.1.val)) (lineDerivative (x.2.2.1.val-x.2.1.val))+
  (10*(1-z.1)/(9*physicalLongHeightFactor alpha z.2))*stripPair k
    (velocityLongMismatch hk (trialExtendedAV alpha z)
      v.1.val (x.2.2.1.val-x.2.1.val) (v.2.2.1.val-v.2.1.val) 0)
    (velocityLongMismatch hk (trialExtendedAV alpha z)
      v.1.val (x.2.2.1.val-x.2.1.val) (v.2.2.1.val-v.2.1.val) 0)+
  trialExtendedHB alpha z*lineL2Pair
    (Real.sqrt z.1 • lineDerivative (trialShortAffine hk x)+lineDerivative x.2.2.2.val)
    (Real.sqrt z.1 • lineDerivative (trialShortAffine hk x)+lineDerivative x.2.2.2.val)+
  (trialExtendedHB alpha z)⁻¹*stripPair k
    (Real.sqrt z.1 • velocityShortRegularMismatch hk (trialExtendedAB alpha z) x v 0+
      velocityShortBubbleMismatch hk (trialExtendedAB alpha z) x v)
    (Real.sqrt z.1 • velocityShortRegularMismatch hk (trialExtendedAB alpha z) x v 0+
      velocityShortBubbleMismatch hk (trialExtendedAB alpha z) x v)

theorem legalVelocityExtendedCost_eq_physical (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (hv : LegalVelocity hk x v) :
    legalVelocityExtendedCost hk alpha (p.u,p.eta) x v=
      p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) 0 := by
  rw [normalizedVelocityLeading_formula hk hp,
    legalVelocity_physical_F_penalty hk hp x v hv,
    physical_normal_weight_U hp,physical_normal_weight_V hp]
  simp only [physicalEdgeHeight_formula hp,physicalEdgeCenter_formula hp,
    legalVelocityExtendedCost,trialExtendedR,trialExtendedN,trialExtendedLU,
    trialExtendedAU,trialExtendedAV,trialExtendedAB,trialExtendedHB]
  rw [mul_add (p.u * (1-alpha) * p.eta), mul_assoc p.u (1-alpha) p.eta]
  rfl

/-- Continuity is a scalar finite-dimensional calculation. The full
polynomial spaces are never equipped with a spurious function norm. -/
theorem legalVelocityExtendedCost_continuousAt (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (x v : PlanarState k alpha) :
    ContinuousAt (fun z => legalVelocityExtendedCost hk alpha z x v) (0,0) := by
  have hL : Continuous trialExtendedLU := by
    unfold trialExtendedLU trialExtendedR RitzPk.PlanarGeometry.s
    fun_prop
  have hN : Continuous (trialExtendedN alpha) := by
    unfold trialExtendedN trialExtendedR RitzPk.PlanarGeometry.s
    fun_prop
  have hM : Continuous (fun z : ℝ × ℝ => physicalLongHeightFactor alpha z.2) := by
    unfold physicalLongHeightFactor
    fun_prop
  have hB : Continuous (trialExtendedHB alpha) := by
    unfold trialExtendedHB
    fun_prop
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
  simp only [legalVelocityExtendedCost,← trial_lineL2Action_apply,← stripAction_apply]
  repeat' apply ContinuousAt.add
  all_goals apply ContinuousAt.mul
  · fun_prop
  · exact continuousAt_const
  · exact continuousAt_fst.mul ((continuousAt_fst.mul hN.continuousAt).div hL.continuousAt hL0)
  · exact continuousAt_const
  · exact hL.continuousAt.div hN.continuousAt hN0
  · apply hpair
    unfold velocityLongMismatch
    fun_prop
  · exact continuousAt_fst.mul (((continuousAt_const.mul continuousAt_fst).mul hM.continuousAt).div
      (continuousAt_const.mul hU.continuousAt) (by norm_num))
  · exact continuousAt_const
  · exact (continuousAt_const.mul hU.continuousAt).div
      (continuousAt_const.mul hM.continuousAt) (mul_ne_zero (by norm_num) hM0)
  · apply hpair
    unfold velocityLongMismatch
    fun_prop
  · exact hB.continuousAt
  · apply hpair
    fun_prop
  · exact hB.continuousAt.inv₀ hB0
  · apply hpair
    unfold velocityShortRegularMismatch velocityShortBubbleMismatch
    fun_prop

theorem legalVelocityExtendedCost_zero (hk : 0 < k) (ha : 0 < alpha)
    (ha' : alpha < 2/3) (x v : PlanarState k alpha) (hv : LegalVelocity hk x v) :
    legalVelocityExtendedCost hk alpha (0,0) x v=runningCost hk x v := by
  have hF0 : lineValue v.1.val 0=alpha*lineValue (lineDerivative x.1.val) 0 := by
    rw [show v.1.val=characteristicVelocity hk alpha x.1.val from hv]
    change -(0*lineValue (lineDerivative x.1.val) 0-
      alpha*lineValue (lineDerivative x.1.val) 0)=_
    ring
  have hU : velocityLongMismatch hk 0 v.1.val x.2.2.1.val v.2.2.1.val 0=longG hk x v := by
    unfold velocityLongMismatch longG
    rw [hF0,add_zero,zero_smul,sub_zero]
    abel
  have hV : velocityLongMismatch hk 0 v.1.val
      (x.2.2.1.val-x.2.1.val) (v.2.2.1.val-v.2.1.val) 0=longG hk x v-longF hk x v := by
    unfold velocityLongMismatch longG longF
    rw [hF0,add_zero,zero_smul,sub_zero,show lineEuler hk (x.2.2.1.val-x.2.1.val) =
      lineEuler hk x.2.2.1.val-lineEuler hk x.2.1.val from (lineEulerLinear hk).map_sub _ _]
    abel
  have hH : velocityShortBubbleMismatch hk 0 x v=shortVelocity hk x v := by
    simp only [velocityShortBubbleMismatch,shortVelocity,zero_smul,sub_zero]
  norm_num [legalVelocityExtendedCost,trialExtendedR,trialExtendedN,trialExtendedLU,
    trialExtendedAU,trialExtendedAV,trialExtendedAB,trialExtendedHB,
    RitzPk.PlanarGeometry.s,physicalLongHeightFactor,hU,hV,hH] <;>
    unfold runningCost planarA planarB lineL2Pair <;>
    field_simp [ha.ne',(sub_pos.mpr ha').ne',
      (show (0:ℝ) < 1-alpha by linarith).ne'] <;> ring

theorem PhysicalSequence.eta_zero (Q : PhysicalSequence alpha) :
    Tendsto (fun j => (Q.parameters j).eta) atTop (𝓝 0) := by
  have h := Q.u_zero.mul Q.eta_over_u_zero
  have hid (j : ℕ) : (Q.parameters j).u*((Q.parameters j).eta/(Q.parameters j).u)=
      (Q.parameters j).eta := by field_simp [(Q.model j).positive.u_pos.ne']
  simpa only [hid,mul_zero] using h

/-- Every original physical sequence has the correct legal leading
limit. The late finite-width error must still be paid separately on
the selected actual family. -/
theorem normalizedVelocityLeading_tendsto (hk : 0 < k)
    (Q : PhysicalSequence alpha) (x v : PlanarState k alpha) (hv : LegalVelocity hk x v) :
    Tendsto (fun j => (Q.parameters j).u*velocityCollarMinimumTotal hk (Q.parameters j)
      (shortScaleInv (Q.parameters j).u x) (shortScaleInv (Q.parameters j).u v) 0)
      atTop (𝓝 (runningCost hk x v)) := by
  have hp := (Q.model 0).positive
  have h := (legalVelocityExtendedCost_continuousAt hk hp.alpha_pos hp.alpha_lt x v).tendsto.comp
    (Q.u_zero.prodMk_nhds Q.eta_zero)
  have hid (j : ℕ) := legalVelocityExtendedCost_eq_physical hk (Q.model j).positive x v hv
  simpa only [Function.comp_def,hid,legalVelocityExtendedCost_zero hk hp.alpha_pos hp.alpha_lt x v hv]
    using! h

end RitzPk.Completion.Planar
