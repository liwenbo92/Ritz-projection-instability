import RitzPk.Completion.Planar.TrajectoryVariations
import RitzPk.Completion.Planar.MixedResolvent

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Topology

variable {k : ℕ} {alpha : ℝ}

namespace FullTrajectory
variable (hk : 0 < k) (ha : 0 < alpha) (ha' : alpha < 2/3)
  (U Y : FullTrajectory (alpha := alpha) hk)

include ha ha' in
/-- The full mixed running cost integrates to the initial calibrated
storage whenever the literal pointwise cancellation holds.  Both paths
are arbitrary complete original trajectories; only the algebraic row
identity is special to the calibrated first path. -/
theorem integralPairing_eq_action_of_null
    (A : RealAction (PlanarState k alpha))
    (hnull : ∀ s, 0 ≤ s →
      fullRunningAction hk alpha (U.state s,U.velocity s) (Y.state s,Y.velocity s)+
        A (U.velocity s) (Y.state s)+A (U.state s) (Y.velocity s)=0) :
    U.integralPairing hk Y=A (U.state 0) (Y.state 0) := by
  have hd (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivAt (fun t => -A (U.state t) (Y.state t))
        (fullRunningAction hk alpha (U.state s,U.velocity s)
          (Y.state s,Y.velocity s)) s := by
    have h := (stateAction_hasDerivAt A U.state Y.state (U.velocity s) (Y.velocity s) s
      (U.derivative s hs) (Y.derivative s hs)).neg
    convert h using 1 <;> try rfl
    linarith [hnull s hs]
  have hzero := stateAction_tendsto_zero A U.state Y.state
    (U.coefficient_tendsto_zero hk) (Y.coefficient_tendsto_zero hk)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((U.pairing_integrable hk Y ha ha').mono_set Ioi_subset_Ici_self)
    (by simpa only [neg_zero] using! hzero.neg)
  simpa only [integralPairing,integral_Ici_eq_integral_Ioi,zero_sub,neg_neg] using h

end FullTrajectory

namespace FullBellmanValue
variable (hk : 0 < k) (ha : 0 < alpha) (ha' : alpha < 2/3)
  (V : FullBellmanValue (alpha := alpha) hk)

include ha ha' in
/-- A full-class instantaneous calibration proves the original value's
entire row.  Attainment is a consequence of the constructed variations
and the value lower bound, rather than an extra premise. -/
theorem row_of_null_pairing (U : FullTrajectory (alpha := alpha) hk)
    (A : RealAction (PlanarState k alpha))
    (hnull : ∀ Y : FullTrajectory (alpha := alpha) hk, ∀ s, 0 ≤ s →
      fullRunningAction hk alpha (U.state s,U.velocity s) (Y.state s,Y.velocity s)+
        A (U.velocity s) (Y.state s)+A (U.state s) (Y.velocity s)=0)
    (x : PlanarState k alpha) : V.P (U.state 0) x=A (U.state 0) x := by
  apply V.row_of_initial_pairing hk ha ha' U (A (U.state 0))
  intro Y
  exact U.integralPairing_eq_action_of_null hk ha ha' Y A (hnull Y)

end FullBellmanValue
end RitzPk.Completion.Planar
