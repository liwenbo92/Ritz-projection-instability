import RitzPk.Completion.Planar.VelocityRawCommonDecay

/-!
# The original lower inequality for arbitrary varying full fields

The competitor is any full actual root-fibre field at each index.
Convergence of its complete central velocity and finite residual is
used exactly as in the original PhysicalAsymptotics.lower contract.
The actual residual bounds bare energy after the two nonnegative
loads are retained and then discarded. The paid finite lower budget
bounds its leading minimum, forcing the raw common scalar to zero.

A continuous complete quadratic action retains both long terms, all
short terms and a harmless unit F penalty. Its moving-input limit is
the original running cost for every legal limiting velocity. This
passes the full lower inequality without assuming the competing
fields minimize, or assuming their bare energies converge.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def velocityScaledShortRootDerivative (hk : 0 < k) (alpha u : ℝ) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  Real.sqrt u • (lineDerivativeLinear k).comp
    ((trialShortAffineLinear hk alpha).comp velocityInputRoot)+
      (lineDerivativeLinear k).comp (velocityRootBlock k alpha 3)

def velocityLowerAction (hk : 0 < k) (alpha : ℝ) (z : ℝ × ℝ) :
    RealAction (VelocityTrialInput k alpha) :=
  velocityRegularAction hk alpha z-
    pullAction (X := VelocityTrialInput k alpha) (trialStateCoefficientAction k alpha) (velocityInputRoot (k := k) (alpha := alpha))+
      trialExtendedHB alpha z • pullAction (X := VelocityTrialInput k alpha) (lineL2Action k)
        (velocityScaledShortRootDerivative hk alpha z.1)

theorem velocityLowerAction_diagonal (hk : 0 < k) (z : ℝ × ℝ)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityLowerAction hk alpha z (x,v,c) (x,v,c)=
      velocityRegularAction hk alpha z (x,v,c) (x,v,c)-stateSq x+
        trialExtendedHB alpha z*lineL2Pair
          (Real.sqrt z.1 • lineDerivative (trialShortAffine hk x)+lineDerivative x.2.2.2.val)
          (Real.sqrt z.1 • lineDerivative (trialShortAffine hk x)+lineDerivative x.2.2.2.val) := by
  simp only [velocityLowerAction,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    pullAction_apply,smul_eq_mul,trialStateCoefficientAction_diagonal,trial_lineL2Action_apply]
  rfl

theorem velocityLowerAction_continuousAt (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (w y : VelocityTrialInput k alpha) :
    ContinuousAt (fun z => velocityLowerAction hk alpha z w y) (0,0) := by
  have hregular := velocityRegularAction_continuousAt hk ha ha' w y
  have hq (t : VelocityTrialInput k alpha) : ContinuousAt
      (fun z : ℝ × ℝ => velocityScaledShortRootDerivative hk alpha z.1 t) (0,0) := by
    simp only [velocityScaledShortRootDerivative,LinearMap.add_apply,LinearMap.smul_apply]
    exact (continuousAt_fst.sqrt.smul continuousAt_const).add continuousAt_const
  have hpair : ContinuousAt (fun z : ℝ × ℝ => lineL2Action k
      (velocityScaledShortRootDerivative hk alpha z.1 w)
      (velocityScaledShortRootDerivative hk alpha z.1 y)) (0,0) := by
    letI : FiniteDimensional ℝ (totalDegreeSpace 1 k) := totalDegreeSpace_finiteDimensional 1 k
    letI : IsModuleTopology ℝ (totalDegreeSpace 1 k) := isModuleTopologyOfFiniteDimensional
    exact (IsModuleTopology.continuous_bilinear_of_finite_left (lineL2Action k)).continuousAt.comp₂ (hq w) (hq y)
  have hB : Continuous (trialExtendedHB alpha) := by unfold trialExtendedHB; fun_prop
  simp only [velocityLowerAction,pullAction_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul]
  exact (hregular.sub continuousAt_const).add (hB.continuousAt.mul hpair)

theorem velocityLowerAction_zero_legal (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (x v : PlanarState k alpha)
    (hv : LegalVelocity hk x v) :
    velocityLowerAction hk alpha (0,0) (x,v,0) (x,v,0)=runningCost hk x v := by
  have hF : velocityFMismatchLinear hk alpha 0 (x,v,0)=0 := by
    change v.1.val+lineConstant k 0+lineEuler hk x.1.val-
      physicalTrialCenter alpha 0 • lineDerivative x.1.val=0
    rw [show v.1.val=characteristicVelocity hk alpha x.1.val from hv]
    simp only [physicalTrialCenter,mul_zero,add_zero]
    change -(lineEuler hk x.1.val-alpha • lineDerivative x.1.val)+0+
      lineEuler hk x.1.val-alpha • lineDerivative x.1.val=0
    module
  have hz : stripPair k (0 : totalDegreeSpace 1 k) 0=0 := by
    simp only [← stripAction_apply,map_zero,LinearMap.zero_apply]
  rw [← legalVelocityExtendedCost_zero hk ha ha' x v hv,
    velocityLowerAction_diagonal,velocityRegularAction_diagonal,hF,hz]
  simp only [legalVelocityExtendedCost,Real.sqrt_zero,zero_smul,zero_add,zero_mul,mul_zero,
    add_zero,sub_zero]
  ring

private theorem velocity_lower_le_sum {f fa u ua v va b ba d x : ℝ}
    (h : f ≤ d) (hF : 0 ≤ fa) (hU : 0 ≤ ua) (hV : 0 ≤ va) :
    x + f + u + v + b - x + ba ≤ fa + d + ua + u + va + v + ba + b := by linarith

/-- The complete short root derivative is retained. Only the positive
F and long tangential terms and excess F penalty are dropped. -/
theorem velocityLowerAction_le_leading (hk : 0 < k) (hp : Positive alpha p)
    (heta : (1-alpha)*p.eta ≤ p.u) (x v : PlanarState k alpha) (c : ℝ) :
    velocityLowerAction hk alpha (p.u,p.eta) (x,v,c) (x,v,c) ≤
      p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c := by
  have hF : velocityFMismatchLinear hk alpha p.eta (x,v,c)=
      velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 0 := by
    rw [velocityPhysicalMismatch,physicalEdgeCenter_formula hp]
    rfl
  have hweight : 1 ≤ p.u/physicalEdgeHeight alpha p.u p.eta 0 := by
    apply (le_div_iff₀ (physicalEdgeHeight_positive hp 0)).mpr
    simpa only [one_mul,physicalEdgeHeight_formula hp,Matrix.cons_val_zero] using heta
  have hpenalty := mul_le_mul_of_nonneg_right hweight (stripPair_nonneg hk
    (velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 0))
  have hFroot := mul_nonneg (mul_nonneg hp.u_pos.le (physicalEdgeHeight_positive hp 0).le)
    (lineL2_nonneg (lineDerivative x.1.val))
  have hUroot := mul_nonneg (mul_nonneg hp.u_pos.le (physicalEdgeHeight_positive hp 1).le)
    (lineL2_nonneg (lineDerivative x.2.2.1.val))
  have hVroot := mul_nonneg (mul_nonneg hp.u_pos.le (physicalEdgeHeight_positive hp 2).le)
    (lineL2_nonneg (lineDerivative (x.2.2.1.val-x.2.1.val)))
  rw [velocityLowerAction_diagonal,velocityRegularAction_diagonal,hF,
    normalizedVelocityLeading_formula hk hp,physical_normal_weight_U hp,physical_normal_weight_V hp]
  simp only [physicalEdgeHeight_formula hp,physicalEdgeCenter_formula hp,
    trialExtendedR,trialExtendedN,trialExtendedLU,trialExtendedAU,trialExtendedAV,
    trialExtendedAB,trialExtendedHB,one_mul] at hFroot hUroot hVroot hpenalty ⊢
  exact velocity_lower_le_sum hpenalty hFroot hUroot hVroot

theorem velocityLowerAction_moving_tendsto (hk : 0 < k) (Q : PhysicalSequence alpha)
    (x : PlanarState k alpha) (v : ℕ → PlanarState k alpha) (v0 : PlanarState k alpha)
    (hv : StateConverges v v0) (hlegal : LegalVelocity hk x v0)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun j => velocityLowerAction hk alpha ((Q.parameters j).u,(Q.parameters j).eta)
      (x,v j,c j) (x,v j,c j)) atTop (𝓝 (runningCost hk x v0)) := by
  have hp := (Q.model 0).positive
  have hA (w y : VelocityTrialInput k alpha) : Tendsto
      (fun j => velocityLowerAction hk alpha ((Q.parameters j).u,(Q.parameters j).eta) w y)
      atTop (𝓝 (velocityLowerAction hk alpha (0,0) w y)) :=
    (velocityLowerAction_continuousAt hk hp.alpha_pos hp.alpha_lt w y).tendsto.comp
      (Q.u_zero.prodMk_nhds Q.eta_zero)
  simpa only [velocityLowerAction_zero_legal hk hp.alpha_pos hp.alpha_lt x v0 hlegal] using
    velocityInputAction_moving_tendsto
      (fun j => velocityLowerAction hk alpha ((Q.parameters j).u,(Q.parameters j).eta))
      (velocityLowerAction hk alpha (0,0)) hA x v v0 hv c 0 hc

/-- The full unchanged lower contract: arbitrary original fields,
complete velocity convergence, residual convergence, legal limit. -/
theorem physicalSequence_variational_lower (hk : 0 < k)
    (Q : PhysicalSequence alpha) (P : RealAction (PlanarState k alpha))
    (hcap : ∀ x y, Tendsto (fun j => (Q.model j).normalizedCap hk x y) atTop (𝓝 (P x y)))
    (hlower : ∀ j x (U : (Q.model j).geometry.Gauge (Q.model j).traceGeometry k),
      ((Q.model j).response k hk).root U=(Q.model j).normalizedRoot hk x →
      (Q.model j).normalizedLeadingMinimum hk U ≤
        (1+physicalSequenceScale j)*(((Q.parameters j).u/(Q.parameters j).epsilon)*
          ((Q.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x)
    (x : PlanarState k alpha)
    (U : ∀ j, (Q.model j).geometry.Gauge (Q.model j).traceGeometry k)
    (v : PlanarState k alpha) (L : ℝ)
    (hroot : ∀ j, ((Q.model j).response k hk).root (U j)=(Q.model j).normalizedRoot hk x)
    (hvelocity : StateConverges (fun j => (Q.model j).normalizedCentralVelocity hk x (U j)) v)
    (hresidual : Tendsto (fun j => (Q.model j).finiteResidual hk x (U j)) atTop (𝓝 L))
    (hlegal : LegalVelocity hk x v) : runningCost hk x v+2*P x v ≤ L := by
  let vj := fun j => (Q.model j).normalizedCentralVelocity hk x (U j)
  let cj := fun j => (Q.model j).normalizedRawCommonVelocity hk (U j)
  let E := fun j => (Q.model j).normalizedBareEnergy hk (U j)
  let G := fun j => (Q.model j).finiteResidual hk x (U j)-2*(Q.model j).normalizedCap hk x (vj j)
  let g := L-2*P x v
  have hmixed := stateAction_converging_right
    (fun j => (Q.model j).normalizedCap hk) P hcap x vj v hvelocity
  have hG : Tendsto G atTop (𝓝 g) := hresidual.sub (hmixed.const_mul 2)
  have hEG (j : ℕ) : E j ≤ G j := (Q.model j).normalizedBareEnergy_le_residual_mixed hk x (U j)
  let B := |g|+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hgB : g < B := by dsimp [B]; linarith [le_abs_self g]
  have hEbound : ∀ᶠ j in atTop, E j ≤ B := by
    filter_upwards [hG.eventually (gt_mem_nhds hgB)] with j hj
    exact (hEG j).trans hj.le
  have hleading : ∀ᶠ j in atTop, (Q.model j).normalizedLeadingMinimum hk (U j) ≤ 2*B+stateSq x := by
    filter_upwards [hEbound] with j hj
    have h := hlower j x (U j) (hroot j)
    have hsmallE := mul_le_mul_of_nonneg_right (physicalSequenceScale_le_one j)
      ((Q.model j).normalizedBareEnergy_nonnegative hk (U j))
    have hsmallX := mul_le_mul_of_nonneg_right (physicalSequenceScale_le_one j) (stateSq_nonneg x)
    change (Q.model j).normalizedLeadingMinimum hk (U j) ≤
      (1+physicalSequenceScale j)*E j+physicalSequenceScale j*stateSq x at h
    change physicalSequenceScale j * E j ≤ 1 * E j at hsmallE
    linarith only [h,hj,hsmallE,hsmallX]
  have hc : Tendsto cj atTop (𝓝 0) := normalizedRawCommonVelocity_tendsto_zero hk Q x U hroot
    (2*B+stateSq x) (by nlinarith [stateSq_nonneg x]) hleading
  have hcost := velocityLowerAction_moving_tendsto hk Q x vj v hvelocity hlegal cj hc
  have hupperlimit : Tendsto
      (fun j => (1+physicalSequenceScale j)*G j+physicalSequenceScale j*stateSq x)
      atTop (𝓝 g) := by
    simpa only [add_zero,one_mul,zero_mul,add_zero] using
      (((tendsto_const_nhds (x := (1:ℝ))).add physicalSequenceScale_zero).mul hG).add
        (physicalSequenceScale_zero.mul_const (stateSq x))
  have hle : ∀ᶠ j in atTop,
      velocityLowerAction hk alpha ((Q.parameters j).u,(Q.parameters j).eta)
        (x,vj j,cj j) (x,vj j,cj j) ≤
          (1+physicalSequenceScale j)*G j+physicalSequenceScale j*stateSq x := by
    filter_upwards [Q.characteristic_weight_eventually] with j hj
    have hcostj := velocityLowerAction_le_leading hk (Q.model j).positive hj x (vj j) (cj j)
    have hlead := hlower j x (U j) (hroot j)
    rw [(Q.model j).normalizedLeadingMinimum_eq_state hk x (U j) (hroot j)] at hlead
    exact hcostj.trans (hlead.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hEG j) (by linarith [physicalSequenceScale_pos j])) _))
  have hlim := le_of_tendsto_of_tendsto hcost hupperlimit hle
  dsimp [g] at hlim
  linarith

end RitzPk.Completion.Planar
