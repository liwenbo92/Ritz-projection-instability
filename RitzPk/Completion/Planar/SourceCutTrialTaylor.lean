import RitzPk.Completion.Planar.SourceCutTrialControl
import RitzPk.Completion.Planar.VelocityLeadingFormula

/-!
# Full four-corner Taylor calculation for the physical sharp trial

The first-order values are evaluated in the actual original F-upper and
B-lower material charts.  The F cut retains its exact 1/(1-epsilon)
factor.  Only proved radial compatibility identifies their common root
value and common raw velocity; the independent retained polynomials of
the actual minimizer are never identified.

The whole source-edge Taylor estimate bounds the error in this genuine
finite corner contrast after division by epsilon.  Constants follow
fixed u and eta and precede the final width, model and complete input.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- Exact values at A,N,C,B, including the finite-width F denominator. -/
theorem velocityReceiverBoundaryAffineValue_corners (hk : 0 < k) (p : Parameters)
    (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) :
    velocityReceiverBoundaryAffineValue hk p x v c e 0=
      ![lineValue (literalCollarTrace hk x 0) 1+
          p.epsilon*lineValue (velocityLiteralEdge hk v c 0) 1,
        lineValue (literalCollarTrace hk x 0) 1-
          p.epsilon*cutWeight alpha p.eta/(1-p.epsilon)*
            lineValue (lineDerivative (literalCollarTrace hk x 0)) 1+
          (p.epsilon/2)*lineValue (velocityLiteralEdge hk v c 0) 1,
        lineValue (literalCollarTrace hk x 3) 0,
        lineValue (literalCollarTrace hk x 3) 0+
          p.epsilon*cutWeight alpha p.eta*
            lineValue (lineDerivative (literalCollarTrace hk x 3)) 0+
          (p.epsilon/2)*lineValue (velocityLiteralEdge hk v c 3) 0] e := by
  fin_cases e <;>
    simp [velocityReceiverBoundaryAffineValue,receiverBoundaryMaterialPoint,
      receiverBoundaryMaterialVertex,receiverBoundaryOwner,receiverBoundaryOwnerCorner,
      receiverBoundaryBase,retainedCollarEdgeIndex,retainedMaterialVertex,
      stripReferenceVertices,sourceCutMinusMaterial,sourceCutPlusMaterial,stripPoint,
      -mul_eq_mul_left_iff,-mul_eq_mul_right_iff] <;> ring

def velocityReceiverFirstOrderCut (hk : 0 < k) (p : Parameters)
    (x v : PlanarState k alpha) (c : ℝ) : ℝ :=
  p.epsilon⁻¹*sourceCutCornerFunctional p.u p.eta
    (fun e => lineValue (velocityReceiverBoundaryFirstOrder hk p x v c e) 0)

theorem velocityReceiverFirstOrderCut_formula (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityReceiverFirstOrderCut hk p x v c=
      (p.u/p.eta)*(lineValue (velocityLiteralEdge hk v c 0) 1+
        (1-alpha)*(1-p.eta)/(1-p.epsilon)*
          lineValue (lineDerivative (literalCollarTrace hk x 0)) 1-
        (1-alpha)*p.eta*lineValue (lineDerivative (literalCollarTrace hk x 3)) 0) := by
  have hx := literalCollarTrace_radial hk x (2 : Fin 4)
  have hv := velocityLiteralEdge_radial hk v c (2 : Fin 4)
  change lineValue (literalCollarTrace hk x 0) 1=lineValue (literalCollarTrace hk x 3) 0 at hx
  change lineValue (velocityLiteralEdge hk v c 0) 1=lineValue (velocityLiteralEdge hk v c 3) 0 at hv
  have hden : 1-p.epsilon≠0 := ne_of_gt (by linarith [hp.epsilon_lt])
  have heta : 1+p.eta≠0 := ne_of_gt (by linarith [hp.eta_pos])
  unfold velocityReceiverFirstOrderCut
  rw [sourceCutCornerFunctional_apply]
  simp [velocityReceiverBoundaryFirstOrder_value,velocityReceiverBoundaryAffineValue_corners]
  rw [← hx,← hv]
  unfold cutWeight
  field_simp [hp.epsilon_pos.ne',hp.eta_pos.ne',hden,heta]
  ring

/-- The difference of the exact first-order corner formula and the
physical F mismatch is solely the explicit finite-width F correction. -/
theorem velocityReceiverFirstOrderCut_mismatch (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityReceiverFirstOrderCut hk p x v c=
      (p.u/p.eta)*lineValue (velocityPhysicalMismatch hk p x v c 0) 1-
        (1-alpha)*p.u*lineValue (lineDerivative (physicalTrialEdgeTrace hk x 3)) 0+
      (p.u/p.eta)*(1-alpha)*(1-p.eta)*(p.epsilon/(1-p.epsilon))*
        lineValue (lineDerivative (physicalTrialEdgeTrace hk x 0)) 1 := by
  rw [velocityReceiverFirstOrderCut_formula hk hp]
  have hcenter := physicalEdgeCenter_formula hp (0 : Fin 4)
  change physicalEdgeCenter alpha p.u p.eta 0=physicalTrialCenter alpha p.eta at hcenter
  have heuler : lineValue (lineEuler hk (physicalTrialEdgeTrace hk x 0)) 1=
      lineValue (lineDerivative (physicalTrialEdgeTrace hk x 0)) 1 := by
    change (1 : ℝ)*directional (linePoint 1) (physicalTrialEdgeTrace hk x 0).val (linePoint 1)=_
    rw [one_mul]
    rfl
  have hden : 1-p.epsilon≠0 := ne_of_gt (by linarith [hp.epsilon_lt])
  simp only [literalCollarTrace,literalCollarPolynomial,show (0 : Fin 4)≠1 by decide,
    show (3 : Fin 4)≠1 by decide,ite_false,velocityLiteralEdge]
  simp only [velocityPhysicalMismatch,lineValue_sub,lineValue_add,lineValue_smul,
    smul_eq_mul,heuler,hcenter,physicalTrialCenter]
  field_simp [hp.eta_pos.ne',hden]
  ring

def velocityReceiverPolynomialCut (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) : ℝ :=
  p.epsilon⁻¹*sourceCutCornerFunctional p.u p.eta
    (fun e => lineValue (velocityReceiverBoundaryPolynomial hk strip hp x v c e) 0)

theorem velocityReceiverPolynomialCut_taylor_uniform (hk : 0 < k)
    (strip : FullStripLift k) (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ (hp : Positive alpha p), p.epsilon ≤ 1/4 →
      ∀ x v : PlanarState k alpha, ∀ c : ℝ,
        |velocityReceiverPolynomialCut hk strip hp x v c-
          velocityReceiverFirstOrderCut hk p x v c| ≤
            p.epsilon*C*Real.sqrt (velocityInputSq (x,v,c)) := by
  obtain ⟨A,hA,hTaylor⟩ := velocityReceiverBoundary_firstOrder_uniform hk strip alpha u eta
  obtain ⟨B,hB,hcontrast⟩ := sourceCutCornerFunctional_uniform_bound u eta
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  refine ⟨B*A,by simpa only [one_mul] using mul_le_mul hB hA zero_le_one hB0,?_⟩
  intro p hu heta hp he x v c
  let w : Fin 4 → ℝ := fun e =>
    lineValue (velocityReceiverBoundaryPolynomial hk strip hp x v c e) 0-
      lineValue (velocityReceiverBoundaryFirstOrder hk p x v c e) 0
  have hb := hcontrast w (A*p.epsilon^2*Real.sqrt (velocityInputSq (x,v,c)))
    (mul_nonneg (mul_nonneg hA0 (sq_nonneg _)) (Real.sqrt_nonneg _))
    (fun e => hTaylor p hu heta hp he x v c e 0 (by norm_num))
  have hid : velocityReceiverPolynomialCut hk strip hp x v c-
      velocityReceiverFirstOrderCut hk p x v c=
        p.epsilon⁻¹*sourceCutCornerFunctional u eta w := by
    unfold velocityReceiverPolynomialCut velocityReceiverFirstOrderCut
    rw [hu,heta]
    rw [← mul_sub]
    congr 1
    exact ((sourceCutCornerFunctional u eta).map_sub _ _).symm
  rw [hid,abs_mul,abs_of_pos (inv_pos.mpr hp.epsilon_pos)]
  calc
    _ ≤ p.epsilon⁻¹*(B*(A*p.epsilon^2*Real.sqrt (velocityInputSq (x,v,c)))) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hp.epsilon_pos.le)
    _ = _ := by field_simp [hp.epsilon_pos.ne']

namespace PhysicalModel
variable (R : PhysicalModel alpha p)

theorem sourceCutField_velocityTrial (hk : 0 < k) (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    R.sourceCutField k (R.normalizedVelocityTrial hk strip he hsg x v c)=
      velocityReceiverPolynomialCut hk strip R.positive
        (shortScaleInv p.u x) (shortScaleInv p.u v) c := by
  have hfield (U : R.geometry.Gauge R.traceGeometry k) :
      R.sourceCutField k U=p.epsilon⁻¹*sourceCutCornerFunctional p.u p.eta
        (fun e => lineValue (receiverExteriorTrace k alpha p (R.receiverRestriction k U) e) 0) := rfl
  rw [hfield,velocityReceiverPolynomialCut]
  exact congrArg (fun w => p.epsilon⁻¹*sourceCutCornerFunctional p.u p.eta w)
    (funext fun e => congrArg (fun f => lineValue f 0)
      (R.normalizedVelocityTrial_receiver_exterior hk strip he hsg x v c e))

end PhysicalModel

end RitzPk.Completion.Planar
