import RitzPk.Completion.Planar.ReceiverAffineCoordinates

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0<k)

/-- Exact corner data of the full stationary solution for one physical
coordinate root trace. Only the original common anchor is subtracted. -/
theorem satelliteCornerModes_physical_coordinate (i : Fin 2) :
    R.satelliteCornerModes hk (R.normalizedTrace hk
      (PhysicalFrameGeometry.polynomialRoot R.geometry R.traceGeometry
        (receiverPhysicalCoordinatePolynomial hk i)))=
      receiverCornerModes p.eta
        (fun e => receiverSourceVertex alpha p e i-R.traceGeometry.anchor.val i) := by
  change receiverCornerModes p.eta (receiverCornerData (R.receiverRestriction k
    (R.normalizedMinimizer hk (R.normalizedTrace hk
      (PhysicalFrameGeometry.polynomialRoot R.geometry R.traceGeometry
        (receiverPhysicalCoordinatePolynomial hk i))))))=_
  rw [R.normalizedMinimizer_harmonic hk
    (receiverPhysicalCoordinatePolynomial hk i)
    (receiverAffinePolynomial_harmonic hk (traceCoordinate i).toAffineMap)]
  apply congrArg (receiverCornerModes p.eta)
  funext e
  change lineValue (receiverExteriorTrace k alpha p
      (R.receiverRestriction k
        (PhysicalFrameGeometry.polynomialGauge R.geometry R.traceGeometry
          (receiverPhysicalCoordinatePolynomial hk i))) e) 0=_
  rw [receiverExteriorTrace_value,receiverSourceEdgePoint_zero] <;> rfl

/-- The two diagonal material-coordinate coefficients of the physical
placement both equal minus its literal epsilon*u*(1-alpha)/2 factor. -/
theorem satelliteCornerModes_coordinate_diagonal (i : Fin 2) :
    R.satelliteCornerModes hk (R.normalizedTrace hk
      (PhysicalFrameGeometry.polynomialRoot R.geometry R.traceGeometry
        (receiverPhysicalCoordinatePolynomial hk i))) ⟨i.val+1,by omega⟩=
      -receiverMaterialRatio alpha p := by
  rw [R.satelliteCornerModes_physical_coordinate hk i]
  have heta : 1+p.eta≠0 := ne_of_gt (by linarith [R.positive.eta_pos])
  let w (j : Fin 2) (e : Fin 4) :=
    receiverSourceVertex alpha p e j-R.traceGeometry.anchor.val j
  fin_cases i
  · change (w 0 1-w 0 3)/(1+p.eta) = _
    simp only [w,receiverSourceVertex_eq_placement,receiverPlacement_similarity,
      receiverSimilarityPoint_x,outer_coord1,outer_coord3]
    norm_num [ofPoint]
    field_simp [heta] <;> ring
  · change (w 1 2+w 1 0-w 1 3-w 1 1)/(1+p.eta) = _
    simp only [w,receiverSourceVertex_eq_placement,receiverPlacement_similarity,
      receiverSimilarityPoint_y,outer_coord0,outer_coord1,outer_coord2,outer_coord3]
    norm_num [ofPoint]
    field_simp [heta] <;> ring

/-- This is the trace of the existing full physical affine operator,
not the definition of a replacement operator with a prescribed trace. -/
theorem satelliteAffineBoundaryPart_trace
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    coefficientTrace (X := PlanarState k alpha) (R.satelliteAffineBoundaryPart hk hsg)=
      -p.epsilon*p.u*(1-alpha)*(1-2*p.eta)*(1-p.zeta) := by
  rw [satelliteAffineBoundaryPart,coefficientTrace_add,
    coefficientTrace_smulRight,coefficientTrace_smulRight]
  change R.satelliteCornerModes hk (R.receiverAffineBoundaryResponse hk hsg 0) 1+
    R.satelliteCornerModes hk (R.receiverAffineBoundaryResponse hk hsg 1) 2=_
  rw [R.receiverAffineBoundaryResponse_eq hk hsg 0,
    R.receiverAffineBoundaryResponse_eq hk hsg 1]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  let a (i : Fin 2) := R.satelliteCornerModes hk (R.normalizedTrace hk
    (PhysicalFrameGeometry.polynomialRoot R.geometry R.traceGeometry
      (receiverPhysicalCoordinatePolynomial hk i)))
  have h0 : a 0 1 = -receiverMaterialRatio alpha p :=
    R.satelliteCornerModes_coordinate_diagonal hk 0
  have h1 : a 1 2 = -receiverMaterialRatio alpha p :=
    R.satelliteCornerModes_coordinate_diagonal hk 1
  change receiverMaterialChildSlope p * a 0 1+receiverMaterialChildSlope p * a 1 2=_
  rw [h0,h1]
  unfold receiverMaterialChildSlope receiverMaterialRatio
  ring

theorem satelliteAffineBoundaryPart_divided_trace
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    coefficientTrace (X := PlanarState k alpha) (R.satelliteAffineBoundaryPart hk hsg)/p.epsilon=
      -p.u*(1-alpha)*(1-2*p.eta)*(1-p.zeta) := by
  rw [R.satelliteAffineBoundaryPart_trace hk hsg]
  field_simp [R.positive.epsilon_pos.ne']
  <;> ring

/-- The divided affine error is identically zero, hence requires no
extra epsilon selection or rate assumption on the same physical sequence. -/
theorem satelliteAffineBoundaryPart_divided_error
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    |coefficientTrace (X := PlanarState k alpha) (R.satelliteAffineBoundaryPart hk hsg)/p.epsilon+
      p.u*(1-alpha)*(1-2*p.eta)*(1-p.zeta)|=0 := by
  rw [R.satelliteAffineBoundaryPart_divided_trace hk hsg]
  simp only [neg_mul,neg_add_cancel,abs_zero]

/-- The actual epsilon-divided affine operator for the original row
contract. Its complete action is retained; its trace is proved below. -/
def satelliteAffineLeadingPart
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    Module.End ℝ (PlanarState k alpha) := p.epsilon⁻¹ • R.satelliteAffineBoundaryPart hk hsg

theorem satelliteAffineLeadingPart_trace
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    coefficientTrace (X := PlanarState k alpha) (R.satelliteAffineLeadingPart hk hsg)=
      -p.u*(1-alpha)*(1-2*p.eta)*(1-p.zeta) := by
  rw [satelliteAffineLeadingPart,coefficientTrace_smul]
  rw [show p.epsilon⁻¹*coefficientTrace (X := PlanarState k alpha) (R.satelliteAffineBoundaryPart hk hsg)=
      coefficientTrace (X := PlanarState k alpha) (R.satelliteAffineBoundaryPart hk hsg)/p.epsilon by
    rw [div_eq_mul_inv,mul_comm]]
  exact R.satelliteAffineBoundaryPart_divided_trace hk hsg

/-- Original physical split with its now-identified actual affine term.
The complete divided remainder and the actual finite cut are unchanged. -/
theorem physicalTraceDefect_affine_source_split
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    physicalTraceDefect R hk=
      -coefficientTrace (X := PlanarState k alpha) (R.normalizedMinimizerVelocityLinear hk)-
        endpointSign k*coefficientTrace (X := PlanarState k alpha) (R.satelliteAffineLeadingPart hk hsg)+
        (endpointSign k/p.u)*R.finiteReceiverCutRow hk (R.sourceReceiverState hk hsg)-
        (endpointSign k/p.epsilon)*coefficientTrace (X := PlanarState k alpha) (R.satelliteCornerRemainder hk hsg) := by
  rw [R.physicalTraceDefect_source_split hk hsg]
  simp only [satelliteAffineLeadingPart,coefficientTrace_smul,div_eq_mul_inv]
  ring

end PhysicalModel
end RitzPk.Completion.Planar
