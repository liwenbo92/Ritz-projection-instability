import RitzPk.Completion.Planar.VelocityTrialRemainder

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def velocityPhysicalMismatch (hk : 0 < k) (p : Parameters)
    (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) : totalDegreeSpace 1 k :=
  velocityRawEdge hk v c e+lineEuler hk (physicalTrialEdgeTrace hk x e)-
    physicalEdgeCenter alpha p.u p.eta e • lineDerivative (physicalTrialEdgeTrace hk x e)

theorem velocityCollarMinimumTotal_eq_physical (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityCollarMinimumTotal hk p x v c=
      ∑ e : Fin 4,
        (physicalEdgeHeight alpha p.u p.eta e*
          lineL2Pair (lineDerivative (physicalTrialEdgeTrace hk x e))
            (lineDerivative (physicalTrialEdgeTrace hk x e))+
        (physicalEdgeHeight alpha p.u p.eta e)⁻¹*
          stripPair k (velocityPhysicalMismatch hk p x v c e) (velocityPhysicalMismatch hk p x v c e)) := by
  unfold velocityCollarMinimumTotal
  apply Finset.sum_congr rfl
  intro e he
  unfold collarMinimumEnergy
  rw [literalCollar_height,literalCollar_center hp]
  unfold literalCollarTrace velocityLiteralEdge literalCollarPolynomial
  by_cases h : e=1
  · simp only [if_pos h]
    exact collarAction_reverse hk _ _ _ _
  · simp only [if_neg h]
    rfl

def velocityLongMismatch (hk : 0 < k) (a : ℝ)
    (F p d : totalDegreeSpace 1 k) (c : ℝ) : totalDegreeSpace 1 k :=
  d+lineConstant k (lineValue F 0+c)+lineEuler hk p-a • lineDerivative p

def velocityShortRegularMismatch (hk : 0 < k) (a : ℝ)
    (x v : PlanarState k alpha) (c : ℝ) : totalDegreeSpace 1 k :=
  trialShortAffine hk v+lineConstant k c+
    lineEuler hk (trialShortAffine hk x)-a • lineDerivative (trialShortAffine hk x)

def velocityShortBubbleMismatch (hk : 0 < k) (a : ℝ)
    (x v : PlanarState k alpha) : totalDegreeSpace 1 k :=
  v.2.2.2.val+lineEuler hk x.2.2.2.val-a • lineDerivative x.2.2.2.val

theorem velocityPhysicalMismatch_longU (hk : 0 < k)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 1=
      velocityLongMismatch hk (physicalEdgeCenter alpha p.u p.eta 1)
        v.1.val x.2.2.1.val v.2.2.1.val c := by
  unfold velocityPhysicalMismatch velocityRawEdge
  rw [(physicalTrial_scaled_edge_traces hk p.u x).2.1,
    (physicalTrial_scaled_edge_traces hk p.u v).2.1,
    trial_lineEuler_add hk,trial_lineDerivative_add,
    trial_lineEuler_constant,trial_lineDerivative_constant,add_zero,add_zero]
  have hc : lineConstant k (lineValue v.1.val 0)+lineConstant k c=
      lineConstant k (lineValue v.1.val 0+c) :=
    ((lineConstantLinear k).map_add _ _).symm
  unfold velocityLongMismatch
  rw [← hc]
  abel

theorem velocityPhysicalMismatch_longV (hk : 0 < k)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 2=
      velocityLongMismatch hk (physicalEdgeCenter alpha p.u p.eta 2)
        v.1.val (x.2.2.1.val-x.2.1.val) (v.2.2.1.val-v.2.1.val) c := by
  unfold velocityPhysicalMismatch velocityRawEdge
  rw [(physicalTrial_scaled_edge_traces hk p.u x).2.2.1,
    (physicalTrial_scaled_edge_traces hk p.u v).2.2.1]
  have hx : x.2.2.1.val+lineConstant k (lineValue x.1.val 0)-x.2.1.val=
      (x.2.2.1.val-x.2.1.val)+lineConstant k (lineValue x.1.val 0) := by abel
  rw [hx,trial_lineEuler_add hk,trial_lineDerivative_add,
    trial_lineEuler_constant,trial_lineDerivative_constant,add_zero,add_zero]
  have hc : lineConstant k (lineValue v.1.val 0)+lineConstant k c=
      lineConstant k (lineValue v.1.val 0+c) :=
    ((lineConstantLinear k).map_add _ _).symm
  unfold velocityLongMismatch
  rw [← hc]
  abel

theorem velocityPhysicalMismatch_short_split (hk : 0 < k)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 3=
      velocityShortRegularMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x v c+
      (Real.sqrt p.u)⁻¹ • velocityShortBubbleMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x v := by
  unfold velocityPhysicalMismatch velocityRawEdge
  rw [(physicalTrial_scaled_edge_traces hk p.u x).2.2.2,
    (physicalTrial_scaled_edge_traces hk p.u v).2.2.2]
  change (trialShortAffine hk v+(Real.sqrt p.u)⁻¹ • v.2.2.2.val)+lineConstant k c+
    lineEulerLinear hk (trialShortAffine hk x+(Real.sqrt p.u)⁻¹ • x.2.2.2.val)-
    physicalEdgeCenter alpha p.u p.eta 3 •
      lineDerivativeLinear k (trialShortAffine hk x+(Real.sqrt p.u)⁻¹ • x.2.2.2.val)=_
  simp only [map_add,map_smul,velocityShortRegularMismatch,velocityShortBubbleMismatch,
    smul_add,smul_sub,smul_smul]
  rw [mul_comm (physicalEdgeCenter alpha p.u p.eta 3) ((Real.sqrt p.u)⁻¹)]
  simp only [trial_lineEuler_as_function, trial_lineDerivative_as_function]
  abel

theorem velocityPhysicalMismatch_short_scaled (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (c : ℝ) :
    Real.sqrt p.u • velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 3=
      Real.sqrt p.u • velocityShortRegularMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x v c+
      velocityShortBubbleMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x v := by
  rw [velocityPhysicalMismatch_short_split,smul_add,smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hp.u_pos).ne',one_smul]

/-- Exact eight-term action. The characteristic penalty and raw common
constant are retained until a later legal-velocity specialization. -/
theorem normalizedVelocityLeading_formula (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (c : ℝ) :
    p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c=
      (p.u*physicalEdgeHeight alpha p.u p.eta 0)*lineL2Pair (lineDerivative x.1.val) (lineDerivative x.1.val)+
      (p.u/physicalEdgeHeight alpha p.u p.eta 0)*stripPair k
        (velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 0)
        (velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 0)+
      (p.u*physicalEdgeHeight alpha p.u p.eta 1)*lineL2Pair (lineDerivative x.2.2.1.val) (lineDerivative x.2.2.1.val)+
      (p.u/physicalEdgeHeight alpha p.u p.eta 1)*stripPair k
        (velocityLongMismatch hk (physicalEdgeCenter alpha p.u p.eta 1) v.1.val x.2.2.1.val v.2.2.1.val c)
        (velocityLongMismatch hk (physicalEdgeCenter alpha p.u p.eta 1) v.1.val x.2.2.1.val v.2.2.1.val c)+
      (p.u*physicalEdgeHeight alpha p.u p.eta 2)*lineL2Pair
        (lineDerivative (x.2.2.1.val-x.2.1.val)) (lineDerivative (x.2.2.1.val-x.2.1.val))+
      (p.u/physicalEdgeHeight alpha p.u p.eta 2)*stripPair k
        (velocityLongMismatch hk (physicalEdgeCenter alpha p.u p.eta 2)
          v.1.val (x.2.2.1.val-x.2.1.val) (v.2.2.1.val-v.2.1.val) c)
        (velocityLongMismatch hk (physicalEdgeCenter alpha p.u p.eta 2)
          v.1.val (x.2.2.1.val-x.2.1.val) (v.2.2.1.val-v.2.1.val) c)+
      physicalEdgeHeight alpha p.u p.eta 3*lineL2Pair
        (Real.sqrt p.u • lineDerivative (trialShortAffine hk x)+lineDerivative x.2.2.2.val)
        (Real.sqrt p.u • lineDerivative (trialShortAffine hk x)+lineDerivative x.2.2.2.val)+
      (physicalEdgeHeight alpha p.u p.eta 3)⁻¹*stripPair k
        (Real.sqrt p.u • velocityShortRegularMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x v c+
          velocityShortBubbleMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x v)
        (Real.sqrt p.u • velocityShortRegularMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x v c+
          velocityShortBubbleMismatch hk (physicalEdgeCenter alpha p.u p.eta 3) x v) := by
  have hdu : lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u x) 1)=
      lineDerivative x.2.2.1.val := by
    rw [(physicalTrial_scaled_edge_traces hk p.u x).2.1,trial_lineDerivative_add,
      trial_lineDerivative_constant,add_zero]
  have hdv : lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u x) 2)=
      lineDerivative (x.2.2.1.val-x.2.1.val) := by
    rw [(physicalTrial_scaled_edge_traces hk p.u x).2.2.1]
    have h : x.2.2.1.val+lineConstant k (lineValue x.1.val 0)-x.2.1.val=
        (x.2.2.1.val-x.2.1.val)+lineConstant k (lineValue x.1.val 0) := by abel
    rw [h,trial_lineDerivative_add,trial_lineDerivative_constant,add_zero]
  have hshortL := trial_lineL2Pair_sqrt_scaling p.u hp.u_pos.le
    (lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u x) 3))
  rw [physicalTrial_short_derivative_scaled hk p.u hp.u_pos] at hshortL
  have hshortN := trial_stripPair_sqrt_scaling p.u hp.u_pos.le
    (velocityPhysicalMismatch hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c 3)
  rw [velocityPhysicalMismatch_short_scaled hk hp] at hshortN
  have hsum (f : Fin 4 → ℝ) : (∑ e, f e)=f 0+f 1+f 2+f 3 := by
    simp [Fin.sum_univ_succ,add_assoc]
  rw [velocityCollarMinimumTotal_eq_physical hk hp,hsum]
  simp only [(physicalTrial_scaled_edge_traces hk p.u x).1,hdu,hdv,
    velocityPhysicalMismatch_longU,velocityPhysicalMismatch_longV]
  rw [hshortL,hshortN]
  simp only [div_eq_mul_inv]
  ring

end RitzPk.Completion.Planar
