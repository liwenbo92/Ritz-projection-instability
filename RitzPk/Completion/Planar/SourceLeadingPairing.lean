import RitzPk.Completion.Planar.VelocityTrialActions
import RitzPk.Completion.Planar.SourceVariation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

def sourceLeadingInput (C : EndpointCalibration k) (alpha : ℝ) :
    VelocityTrialInput k alpha := (0,sourceState C alpha,lineValue C.Kone alpha)

theorem velocityPhysicalMismatch_source (hk : 0<k) (p : Parameters)
    (C : EndpointCalibration k) (e : Fin 4) :
    velocityPhysicalMismatch hk p (shortScaleInv p.u (0 : PlanarState k alpha))
      (shortScaleInv p.u (sourceState C alpha)) (lineValue C.Kone alpha) e=
      sourceVelocity C hk e := by
  rw [map_zero,sourceState_shortScaleInv]
  unfold velocityPhysicalMismatch
  rw [show physicalTrialEdgeTrace hk (0 : PlanarState k alpha) e=0 from
    (physicalTrialEdgeTraceLinear hk alpha e).map_zero]
  change velocityRawEdge hk (sourceState C alpha) (lineValue C.Kone alpha) e+
    lineEulerLinear hk 0-physicalEdgeCenter alpha p.u p.eta e • lineDerivativeLinear k 0=_
  rw [map_zero,map_zero,smul_zero,add_zero,sub_zero,sourceVelocity_raw]

/-- Exact use of endpoint calibration on the full characteristic
polynomial, with the entire short-edge source polynomial retained. -/
theorem normalizedVelocityLeading_source_pairing (hk : 0<k)
    (p : Parameters) (hp : Positive alpha p) (C : EndpointCalibration k)
    (w : VelocityTrialInput k alpha) :
    (1-alpha)*normalizedVelocityLeadingAction hk p w (sourceLeadingInput C alpha)=
      (p.u/p.eta)*lineValue (velocityPhysicalMismatchLinear hk p 0 w) 1+
      (p.u/(1-p.eta))*stripPair k (velocityPhysicalMismatchLinear hk p 3 w)
        (lineEndpointAffine hk (endpointDimension k) 0) := by
  have hroot (e : Fin 4) : physicalTrialEdgeTrace hk
      (shortScaleInv p.u (sourceLeadingInput C alpha).1) e=0 := by
    change physicalTrialEdgeTrace hk (shortScaleInv p.u (0 : PlanarState k alpha)) e=0
    rw [map_zero]
    exact (physicalTrialEdgeTraceLinear hk alpha e).map_zero
  have hsource (e : Fin 4) : velocityPhysicalMismatch hk p
      (shortScaleInv p.u (sourceLeadingInput C alpha).1)
      (shortScaleInv p.u (sourceLeadingInput C alpha).2.1)
      (sourceLeadingInput C alpha).2.2 e=sourceVelocity C hk e :=
    velocityPhysicalMismatch_source hk p C e
  have hd0 : lineDerivative (0 : totalDegreeSpace 1 k)=0 := (lineDerivativeLinear k).map_zero
  have hl0 (q : totalDegreeSpace 1 k) : lineL2Pair q 0=0 := (lineL2Action k q).map_zero
  have hs0 (q : totalDegreeSpace 1 k) : stripPair k q 0=0 := by
    simpa only [stripAction_apply] using (stripAction k q).map_zero
  have hsum (f : Fin 4 → ℝ) : (∑ e,f e)=f 0+f 1+f 2+f 3 := by
    simp [Fin.sum_univ_succ,add_assoc]
  have hpair : normalizedVelocityLeadingAction hk p w (sourceLeadingInput C alpha)=
      p.u*((physicalEdgeHeight alpha p.u p.eta 0)⁻¹*
        lineValue (velocityPhysicalMismatchLinear hk p 0 w) 1+
      (physicalEdgeHeight alpha p.u p.eta 3)⁻¹*
        stripPair k (velocityPhysicalMismatchLinear hk p 3 w)
          (lineEndpointAffine hk (endpointDimension k) 0)) := by
    rw [normalizedVelocityLeadingAction_apply,hsum]
    simp only [hroot,hd0,hl0,hsource,show sourceVelocity C hk 0=C.Kone from rfl,
      show sourceVelocity C hk 1=0 from rfl,show sourceVelocity C hk 2=0 from rfl,
      hs0,mul_zero,zero_add,add_zero,C.right] <;> rfl
  have h0 : physicalEdgeHeight alpha p.u p.eta 0=(1-alpha)*p.eta :=
    physicalEdgeHeight_formula hp 0
  have h3 : physicalEdgeHeight alpha p.u p.eta 3=(1-alpha)*(1-p.eta) :=
    physicalEdgeHeight_formula hp 3
  rw [hpair,h0,h3]
  have ha : 1-alpha≠0 := by linarith [hp.alpha_lt]
  have heta : 1-p.eta≠0 := by linarith [hp.eta_lt]
  field_simp [ha,hp.eta_pos.ne',heta]
  <;> ring

/-- Literal main term in the source-cut expansion. This linear
functional retains the complete physical short polynomial and derivative. -/
def sourceLeadingMainCut (hk : 0<k) (p : Parameters) :
    Module.Dual ℝ (VelocityTrialInput k alpha) :=
  (p.u/p.eta) • ((lineEval k 1).comp (velocityPhysicalMismatchLinear hk p 0))-
    ((1-alpha)*p.u) • ((lineEval k 0).comp
      ((lineDerivativeLinear k).comp (velocityPhysicalRootLinear hk p.u 3)))

theorem sourceLeadingMainCut_apply (hk : 0<k) (p : Parameters)
    (w : VelocityTrialInput k alpha) :
    sourceLeadingMainCut hk p w=
      (p.u/p.eta)*lineValue (velocityPhysicalMismatchLinear hk p 0 w) 1-
      (1-alpha)*p.u*lineValue
        (lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u w.1) 3)) 0 := rfl

/-- The characteristic term cancels exactly. No large 1/eta factor
remains in the source-pairing error; the full short-block terms remain. -/
theorem sourceLeadingMainCut_sub_pairing (hk : 0<k) (p : Parameters)
    (hp : Positive alpha p) (C : EndpointCalibration k) (w : VelocityTrialInput k alpha) :
    sourceLeadingMainCut hk p w-
      (1-alpha)*normalizedVelocityLeadingAction hk p w (sourceLeadingInput C alpha)=
      -(1-alpha)*p.u*lineValue
        (lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u w.1) 3)) 0-
      (p.u/(1-p.eta))*stripPair k (velocityPhysicalMismatchLinear hk p 3 w)
        (lineEndpointAffine hk (endpointDimension k) 0) := by
  rw [sourceLeadingMainCut_apply,normalizedVelocityLeading_source_pairing hk p hp C w]
  ring

end RitzPk.Completion.Planar
