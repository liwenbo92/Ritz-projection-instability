import RitzPk.Completion.Planar.VelocityTrialActions
import RitzPk.Completion.Planar.RawVelocityControl
import V09Audit.BandPerturb

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def bandScale (u : ℝ) : Module.End ℝ (VelocityTrialInput k alpha) :=
  ((shortScale u).comp velocityInputRoot).prod
    (((shortScale u).comp velocityInputVelocity).prod velocityInputCommon)

/-- Physical, unscaled four-edge energy, with the common constant still free. -/
def bandH (hk : 0 < k) (p : Parameters) : RealAction (VelocityTrialInput k alpha) :=
  p.u⁻¹ • pullAction (normalizedVelocityLeadingAction hk p) (bandScale p.u)

theorem bandH_diag (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (c : ℝ) :
    bandH hk p (x,v,c) (x,v,c) = velocityCollarMinimumTotal hk p x v c := by
  rw [bandH,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,pullAction_apply,
    normalizedVelocityLeadingAction_diagonal hk p hp]
  change p.u⁻¹ * (p.u * velocityCollarMinimumTotal hk p
    (shortScaleInv p.u (shortScale p.u x)) (shortScaleInv p.u (shortScale p.u v)) c) = _
  rw [(shortScale_inverse _ hp.u_pos x).2,(shortScale_inverse _ hp.u_pos v).2,
    inv_mul_cancel_left₀ hp.u_pos.ne']

theorem bandH_symm (hk : 0 < k) (p : Parameters) :
    actionSymmetric (bandH (alpha := alpha) hk p) := by
  intro x y
  simp only [bandH, LinearMap.smul_apply,pullAction_apply]
  rw [normalizedVelocityLeadingAction_symmetric hk p]

theorem bandH_pos (hk : 0 < k) (hp : Positive alpha p)
    (w : PlanarState k alpha × ℝ) (hw : w ≠ 0) :
    0 < bandH hk p (0,w) (0,w) := by
  rcases w with ⟨v,c⟩
  have existsEdge : ∃ e, velocityRawEdge hk v c e ≠ 0 := by
    by_contra! he
    have h : (shortScale p.u v,c) = (0 : PlanarState k alpha × ℝ) := by
      apply rawVelocityTraceLinear_injective hk hp.u_pos
      rw [map_zero]
      funext e
      change literalCollarPolynomial e
        (physicalTrialEdgeTrace hk (shortScaleInv p.u (shortScale p.u v)) e + lineConstant k c) = 0
      rw [(shortScale_inverse _ hp.u_pos v).2,show physicalTrialEdgeTrace hk v e +
        lineConstant k c = 0 from he e]
      exact (literalCollarPolynomialLinear k e).map_zero
    have hv := congrArg (shortScaleInv p.u) (congrArg Prod.fst h)
    change shortScaleInv p.u (shortScale p.u v) = shortScaleInv p.u (0 : PlanarState k alpha) at hv
    rw [(shortScale_inverse _ hp.u_pos v).2,map_zero] at hv
    have hc : c = 0 := congrArg Prod.snd h
    exact hw (Prod.ext hv hc)
  obtain ⟨e,he⟩ := existsEdge
  rw [bandH_diag hk hp,velocityCollarMinimumTotal_eq_physical hk hp]
  apply Finset.sum_pos'
  · intro i _
    exact add_nonneg (mul_nonneg (physicalEdgeHeight_positive hp i).le (lineL2_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (physicalEdgeHeight_positive hp i).le) (stripPair_nonneg hk _))
  · refine ⟨e,Finset.mem_univ _,add_pos_of_nonneg_of_pos
      (mul_nonneg (physicalEdgeHeight_positive hp e).le (lineL2_nonneg _))
      (mul_pos (inv_pos.mpr (physicalEdgeHeight_positive hp e)) (stripPair_positive hk _ ?_))⟩
    unfold velocityPhysicalMismatch
    rw [show physicalTrialEdgeTrace hk (0 : PlanarState k alpha) e=0 from
      (physicalTrialEdgeTraceLinear hk alpha e).map_zero,
      show lineEuler hk 0 = 0 from (lineEulerLinear hk).map_zero,
      show lineDerivative (0 : totalDegreeSpace 1 k) = 0 from (lineDerivativeLinear k).map_zero,
      smul_zero,add_zero,sub_zero]
    exact he
end RitzPk.Completion.Planar
end
