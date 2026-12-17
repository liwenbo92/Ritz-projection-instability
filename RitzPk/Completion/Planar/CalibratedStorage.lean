import RitzPk.Completion.Planar.CalibratedStorageForms
import RitzPk.Completion.Planar.UnforcedTrajectory

/-!
# Full mixed calibration against every original comparison trajectory

The recovered polynomial gate and common control are transported to the
literal complete-state running action.  The static bilinear storage
absorbs both the q-storage derivative and the full F forcing via the
inherited mixed functional's characteristic resolvent.  The comparison
has arbitrary F,q,c,H and only its original characteristic equation is
used.  The actual unforced path supplies all calibration gates below.

The final derivative and terminal statements use the existing complete
coefficient calculus; they do not replace the trajectory class.  Source
is written but has not been locally elaborated or kernel checked.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Polynomial
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ}

theorem endpointRate_lt_one (ha : 0 < alpha) (ha' : alpha < 2/3) :
    endpointRate alpha < 1 := by
  apply (sq_lt_sq₀ (endpointRate_pos ha').le (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [endpointRate_sq ha']
  nlinarith

/-- Only the first path has zero short state and velocity.  The second
path's full short block remains arbitrary and contributes zero by
bilinearity of the literal physical action. -/
theorem fullRunningAction_long_only (hk : 0 < k) (x v y w : PlanarState k alpha)
    (hxH : x.2.2.2 = 0) (hvH : v.2.2.2 = 0) :
    fullRunningAction hk alpha (x,v) (y,w) =
      planarA alpha*RitzPk.Strip.exactPair k
        (linePolynomialOf (longG hk x v)) (linePolynomialOf (longG hk y w))+
      planarB alpha*RitzPk.Strip.exactPair k
        (linePolynomialOf (longG hk x v)-RitzPk.Strip.transportVelocity
          (lineAnchorFactor hk x.2.1) (lineAnchorFactor hk v.2.1))
        (linePolynomialOf (longG hk y w)-RitzPk.Strip.transportVelocity
          (lineAnchorFactor hk y.2.1) (lineAnchorFactor hk w.2.1)) := by
  have hD : shortDerivativeLinear k alpha (x,v) = 0 := by
    change lineDerivativeLinear k x.2.2.2.val = 0
    rw [hxH]
    exact (lineDerivativeLinear k).map_zero
  have hV : shortVelocityLinear hk alpha (x,v) = 0 := by
    change v.2.2.2.val+lineEulerLinear hk x.2.2.2.val = 0
    rw [hxH,hvH]
    simp only [Submodule.coe_zero,map_zero,zero_add]
  simp only [fullRunningAction,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,pullAction_apply,hD,hV,map_zero,LinearMap.zero_apply,mul_zero,add_zero,
    LinearMap.sub_apply,longGLinear_apply,longFLinear_apply,stripAction_apply,
    stripPair_eq_exactPair,linePolynomialOf_sub,linePolynomialOf_longF_factor]

/-- Static algebraic calibration.  The premises are precisely the
recovered full polynomial gates and the comparison's original legal
velocity equation; no integrated pairing or value row is a premise. -/
theorem calibratedStorageAction_pairing_zero_of_gates (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (x v y w : PlanarState k alpha)
    (hxH : x.2.2.2 = 0) (hvH : v.2.2.2 = 0)
    (hlegal : LegalVelocity hk y w)
    (hx : lineValue v.2.1.val 0 = -endpointRate alpha*lineValue x.2.1.val 0)
    (hgate : RitzPk.Strip.correctedVelocity (lineAnchorFactor hk x.2.1)
      (lineAnchorFactor hk v.2.1) =
        C ((1-endpointRate alpha)*lineValue x.2.1.val 0)*RitzPk.Strip.endpointProfile k)
    (hcontrol : linePolynomialOf (longG hk x v) =
      C (planarB alpha/(planarA alpha+planarB alpha))*
        RitzPk.Strip.transportVelocity (lineAnchorFactor hk x.2.1) (lineAnchorFactor hk v.2.1)+
      C ((planarB alpha/(planarA alpha+planarB alpha))*endpointRate alpha*
        lineValue x.2.1.val 0)*RitzPk.Strip.endpointProfile k) :
    fullRunningAction hk alpha (x,v) (y,w)+
      calibratedStorageAction hk alpha ha' v y+
      calibratedStorageAction hk alpha ha' x w = 0 := by
  have hcoeff := planar_coefficients alpha ha ha'
  have hC : planarA alpha+planarB alpha ≠ 0 := hcoeff.2.2.1.ne'
  have hM : planarA alpha*planarB alpha/(planarA alpha+planarB alpha) = (5/3:ℝ) :=
    hcoeff.2.2.2.2
  have hmu : planarB alpha*endpointRate alpha^2 =
      planarA alpha*planarB alpha/(planarA alpha+planarB alpha) :=
    (planarB_endpointRate_sq ha').trans hM.symm
  have hrow := RitzPk.Strip.calibrated_mixedRow_cancel k hk
    (planarA alpha) (planarB alpha) (endpointRate alpha)
    (lineValue x.2.1.val 0) (lineValue v.2.1.val 0)
    (alpha*lineValue (lineDerivative y.1.val) 0) hC hmu hx
    (lineAnchorFactor hk x.2.1) (lineAnchorFactor hk v.2.1)
    (lineAnchorFactor hk y.2.1) (lineAnchorFactor hk w.2.1)
    (linePolynomialOf (longG hk x v)) (linePolynomialOf (longG hk y w))
    (lineAnchorFactor_degree hk x.2.1) (lineAnchorFactor_degree hk y.2.1)
    (lineAnchorFactor_degree hk w.2.1) (linePolynomialOf_degree (longG hk y w))
    hgate hcontrol (linePolynomialOf_longG_endpoint hk y w)
  rw [← fullRunningAction_long_only hk x v y w hxH hvH] at hrow
  simp only [hM,RitzPk.Strip.storageRate,lineAnchorFactor_endpoint] at hrow
  change fullRunningAction hk alpha (x,v) (y,w)+
      (5/3:ℝ)*(RitzPk.Strip.storage (lineAnchorFactor hk v.2.1) (lineAnchorFactor hk y.2.1)+
        RitzPk.Strip.storage (lineAnchorFactor hk x.2.1) (lineAnchorFactor hk w.2.1)) =
      -calibrationEndpointCoefficient k alpha*
        (lineValue v.2.1.val 0*lineValue y.2.1.val 0+
          lineValue x.2.1.val 0*lineValue w.2.1.val 0)+
      (planarB alpha*endpointRate alpha/endpointDimension k)*lineValue x.2.1.val 0*
        (alpha*lineValue (lineDerivative y.1.val) 0) at hrow
  have hforcing : lineValue v.2.1.val 0*mixedFunctional alpha y.1.val+
      lineValue x.2.1.val 0*mixedFunctional alpha w.1.val =
      -(planarB alpha*endpointRate alpha/endpointDimension k)*lineValue x.2.1.val 0*
        (alpha*lineValue (lineDerivative y.1.val) 0) := by
    change w.1.val = characteristicVelocity hk alpha y.1.val at hlegal
    calc
      _ = lineValue x.2.1.val 0*(mixedFunctional alpha w.1.val-
          endpointRate alpha*mixedFunctional alpha y.1.val) := by rw [hx]; ring
      _ = _ := by rw [hlegal,mixedFunctional_resolvent hk ha' y.1.val]; ring
  rw [calibratedStorageAction_apply,calibratedStorageAction_apply]
  linear_combination hrow+hforcing

/-- The canonical calibrated unforced path uses the physical A,B ratio
and the positive endpoint rate.  q and c are arbitrary original data. -/
def calibratedUnforcedTrajectory (hk : 0 < k) (ha : 0 < alpha) (ha' : alpha < 2/3)
    (q : lineAnchor k 1) (c : lineAnchor k 0) : FullTrajectory (alpha := alpha) hk :=
  unforcedTrajectory hk (planarB alpha/(planarA alpha+planarB alpha))
    (endpointRate alpha) (endpointRate_pos ha') (endpointRate_lt_one ha ha') q c

@[simp] theorem calibratedUnforcedTrajectory_initial (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (q : lineAnchor k 1) (c : lineAnchor k 0) :
    (calibratedUnforcedTrajectory hk ha ha' q c).state 0 = (0,q,c,0) :=
  unforcedTrajectory_initial hk _ _ _ _ q c

theorem calibratedUnforcedTrajectory_qFactor (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (q : lineAnchor k 1) (c : lineAnchor k 0) (s : ℝ) :
    lineAnchorFactor hk ((calibratedUnforcedTrajectory hk ha ha' q c).state s).2.1 =
      RitzPk.Strip.qFactorPath k (endpointRate alpha) (lineAnchorFactor hk q) s := by
  apply anchored_injective
  rw [lineAnchorFactor_identity]
  exact unforcedTrajectory_q_polynomial hk _ _ _ _ q c s

theorem calibratedUnforcedTrajectory_qVelocityFactor (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (q : lineAnchor k 1) (c : lineAnchor k 0) (s : ℝ) :
    lineAnchorFactor hk ((calibratedUnforcedTrajectory hk ha ha' q c).velocity s).2.1 =
      RitzPk.Strip.qFactorVel k (endpointRate alpha) (lineAnchorFactor hk q) s := by
  apply anchored_injective
  rw [lineAnchorFactor_identity]
  exact unforcedTrajectory_qVelocity_polynomial hk _ _ _ _ q c s

/-- Actual constructor discharge of every gate in the static algebraic
lemma.  The comparison state and velocity are arbitrary complete states. -/
theorem calibratedUnforcedTrajectory_pairing_zero (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (q : lineAnchor k 1) (c : lineAnchor k 0)
    (s : ℝ) (y w : PlanarState k alpha) (hlegal : LegalVelocity hk y w) :
    fullRunningAction hk alpha
      ((calibratedUnforcedTrajectory hk ha ha' q c).state s,
        (calibratedUnforcedTrajectory hk ha ha' q c).velocity s) (y,w)+
      calibratedStorageAction hk alpha ha' ((calibratedUnforcedTrajectory hk ha ha' q c).velocity s) y+
      calibratedStorageAction hk alpha ha' ((calibratedUnforcedTrajectory hk ha ha' q c).state s) w = 0 := by
  let U := calibratedUnforcedTrajectory hk ha ha' q c
  have hp : lineAnchorFactor hk (U.state s).2.1 =
      RitzPk.Strip.qFactorPath k (endpointRate alpha) (lineAnchorFactor hk q) s :=
    calibratedUnforcedTrajectory_qFactor hk ha ha' q c s
  have hv : lineAnchorFactor hk (U.velocity s).2.1 =
      RitzPk.Strip.qFactorVel k (endpointRate alpha) (lineAnchorFactor hk q) s :=
    calibratedUnforcedTrajectory_qVelocityFactor hk ha ha' q c s
  have he : lineValue (U.state s).2.1.val 0 =
      RitzPk.Strip.endpointPath (endpointRate alpha) (lineAnchorFactor hk q) s := by
    simpa only [RitzPk.Strip.endpointPath,lineAnchorFactor_endpoint] using!
      unforcedTrajectory_endpoint (alpha := alpha) hk
        (planarB alpha/(planarA alpha+planarB alpha)) (endpointRate alpha)
        (endpointRate_pos ha') (endpointRate_lt_one ha ha') q c s
  have hev : lineValue (U.velocity s).2.1.val 0 =
      -endpointRate alpha*RitzPk.Strip.endpointPath (endpointRate alpha) (lineAnchorFactor hk q) s := by
    simpa only [RitzPk.Strip.endpointPath,lineAnchorFactor_endpoint] using!
      unforcedTrajectory_endpoint_velocity (alpha := alpha) hk
        (planarB alpha/(planarA alpha+planarB alpha)) (endpointRate alpha)
        (endpointRate_pos ha') (endpointRate_lt_one ha ha') q c s
  have hG : linePolynomialOf (longG hk (U.state s) (U.velocity s)) =
      RitzPk.Strip.unforcedControl k (planarB alpha/(planarA alpha+planarB alpha))
        (endpointRate alpha) (lineAnchorFactor hk q) s :=
    unforcedTrajectory_longG_polynomial hk _ _ _ _ q c s
  apply calibratedStorageAction_pairing_zero_of_gates hk ha ha' (U.state s) (U.velocity s) y w
  · exact unforcedTrajectory_H hk _ _ _ _ q c s
  · exact unforcedTrajectory_velocity_H hk _ _ _ _ q c s
  · exact hlegal
  · rw [he]
    exact hev
  · rw [hp,hv,he]
    exact RitzPk.Strip.qFactor_corrected k (endpointRate alpha) (lineAnchorFactor hk q) s
  · rw [hG,hp,hv,he]
    exact RitzPk.Strip.unforcedControl_calibrated k
      (planarB alpha/(planarA alpha+planarB alpha)) (endpointRate alpha) (lineAnchorFactor hk q) s

namespace FullTrajectory

theorem calibratedStorage_hasDerivAt (hk : 0 < k) (ha : 0 < alpha) (ha' : alpha < 2/3)
    (q : lineAnchor k 1) (c : lineAnchor k 0) (Y : FullTrajectory (alpha := alpha) hk)
    (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun t => calibratedStorageAction hk alpha ha'
      ((calibratedUnforcedTrajectory hk ha ha' q c).state t) (Y.state t))
      (-fullRunningAction hk alpha
        ((calibratedUnforcedTrajectory hk ha ha' q c).state s,
          (calibratedUnforcedTrajectory hk ha ha' q c).velocity s)
        (Y.state s,Y.velocity s)) s := by
  have hd := stateAction_hasDerivAt (calibratedStorageAction hk alpha ha')
    (calibratedUnforcedTrajectory hk ha ha' q c).state Y.state
    ((calibratedUnforcedTrajectory hk ha ha' q c).velocity s) (Y.velocity s) s
    ((calibratedUnforcedTrajectory hk ha ha' q c).derivative s hs) (Y.derivative s hs)
  convert hd using 1
  linarith [calibratedUnforcedTrajectory_pairing_zero hk ha ha' q c s
    (Y.state s) (Y.velocity s) (Y.legal s hs)]

theorem calibratedStorage_tendsto_zero (hk : 0 < k) (ha : 0 < alpha) (ha' : alpha < 2/3)
    (q : lineAnchor k 1) (c : lineAnchor k 0) (Y : FullTrajectory (alpha := alpha) hk) :
    Tendsto (fun t => calibratedStorageAction hk alpha ha'
      ((calibratedUnforcedTrajectory hk ha ha' q c).state t) (Y.state t)) atTop (𝓝 0) :=
  stateAction_tendsto_zero (calibratedStorageAction hk alpha ha')
    (calibratedUnforcedTrajectory hk ha ha' q c).state Y.state
    ((calibratedUnforcedTrajectory hk ha ha' q c).coefficient_tendsto_zero hk)
    (Y.coefficient_tendsto_zero hk)

end FullTrajectory
end RitzPk.Completion.Planar
