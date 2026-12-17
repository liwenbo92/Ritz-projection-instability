import RitzPk.Completion.Planar.ReceiverAffineCoordinates
import RitzPk.Completion.Planar.VelocityTrialInput
import RitzPk.Completion.Planar.PolynomialStateBounds

/-! First-order data on A,N,C,B in the original, unscaled variables.
The two coordinate modes are evaluated by the actual stationary affine
solve. The source column is the full receiver solve for g, with no
additional short-edge or amplitude scaling. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def cornerF (hk : 0 < k) : Module.Dual ℝ (PlanarState k alpha) :=
  (lineEval k 1).comp ((lineDerivativeLinear k).comp (literalCollarTraceLinear hk alpha 0))

def cornerB (hk : 0 < k) : Module.Dual ℝ (PlanarState k alpha) :=
  (lineEval k 0).comp ((lineDerivativeLinear k).comp (literalCollarTraceLinear hk alpha 3))

def cornerSpeed (hk : 0 < k) : Module.Dual ℝ (VelocityTrialInput k alpha) :=
  (lineEval k 1).comp ((literalCollarPolynomialLinear k 0).comp
    (((physicalTrialEdgeTraceLinear hk alpha 0).comp velocityInputVelocity) +
      (lineConstantLinear k).comp velocityInputCommon))

def cornerValues (hk : 0 < k) (p : Parameters) :
    VelocityTrialInput k alpha →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi ![cornerSpeed hk,
    (1/2:ℝ) • cornerSpeed hk - cutWeight alpha p.eta • ((cornerF hk).comp velocityInputRoot),
    0, (1/2:ℝ) • cornerSpeed hk + cutWeight alpha p.eta • ((cornerB hk).comp velocityInputRoot)]

theorem cornerValues_apply (hk : 0 < k) (p : Parameters) (x v : PlanarState k alpha) (c : ℝ) :
    cornerValues hk p (x,v,c) =
      ![lineValue (velocityLiteralEdge hk v c 0) 1,
        1/2 * lineValue (velocityLiteralEdge hk v c 0) 1 -
          cutWeight alpha p.eta * lineValue (lineDerivative (literalCollarTrace hk x 0)) 1,
        0, 1/2 * lineValue (velocityLiteralEdge hk v c 0) 1 +
          cutWeight alpha p.eta * lineValue (lineDerivative (literalCollarTrace hk x 3)) 0] := by
  funext e
  fin_cases e <;> rfl

def cornerLift (hk : 0 < k) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    VelocityTrialInput k alpha →ₗ[ℝ] ReceiverFields k alpha p :=
  (receiverCornerRepresentative hk hsg).comp (cornerValues hk p)

theorem cornerLift_exterior (hk : 0 < k) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (w : VelocityTrialInput k alpha) (e : Fin 4) :
    receiverExteriorTrace k alpha p (cornerLift hk hsg w) e =
      lineEndpointAffine hk (cornerValues hk p w e) (cornerValues hk p w (e+1)) :=
  receiverCornerRepresentative_exterior hk hsg _ e

def cornerRow (hk : 0 < k) (p : Parameters) : Module.Dual ℝ (VelocityTrialInput k alpha) :=
  cornerSpeed hk + ((1-alpha)*(1-p.eta)) • ((cornerF hk).comp velocityInputRoot) -
    ((1-alpha)*p.eta) • ((cornerB hk).comp velocityInputRoot)

theorem cornerRow_apply (hk : 0 < k) (p : Parameters) (x v : PlanarState k alpha) (c : ℝ) :
    cornerRow hk p (x,v,c) = lineValue (velocityLiteralEdge hk v c 0) 1 +
      (1-alpha)*(1-p.eta) * lineValue (lineDerivative (literalCollarTrace hk x 0)) 1 -
      (1-alpha)*p.eta * lineValue (lineDerivative (literalCollarTrace hk x 3)) 0 := rfl

def cornerX (hk : 0 < k) : Module.Dual ℝ (PlanarState k alpha) :=
  (-(1-alpha)/2) • (cornerF hk + cornerB hk)

def cornerY (hk : 0 < k) : Module.Dual ℝ (PlanarState k alpha) :=
  ((1-alpha)/2) • (cornerF hk - cornerB hk)

private theorem corner_coefficients (hk : 0 < k) (hp : 1+p.eta ≠ 0)
    (w : VelocityTrialInput k alpha) :
    receiverCornerModes p.eta (cornerValues hk p w) 1 = cornerX hk w.1 ∧
    receiverCornerModes p.eta (cornerValues hk p w) 2 = cornerY hk w.1 ∧
    receiverCornerModes p.eta (cornerValues hk p w) 3 = -cornerRow hk p w := by
  let d := cornerSpeed hk w
  let f := cornerF hk w.1
  let b := cornerB hk w.1
  let l := cutWeight alpha p.eta
  change (1/2*d-l*f-(1/2*d+l*b))/(1+p.eta) = (-(1-alpha)/2)*(f+b) ∧
    (0+d-(1/2*d+l*b)-(1/2*d-l*f))/(1+p.eta) = ((1-alpha)/2)*(f-b) ∧
    (p.eta*0+(2-2*p.eta)*(1/2*d-l*f)+2*p.eta*(1/2*d+l*b)-(2+p.eta)*d)/(1+p.eta) =
      -(d+(1-alpha)*(1-p.eta)*f-(1-alpha)*p.eta*b)
  unfold l cutWeight
  constructor
  · field_simp [hp]; ring
  constructor <;> field_simp [hp] <;> ring

namespace PhysicalModel

variable (R : PhysicalModel alpha p) (hk : 0 < k)

def cornerCoordinate (i : Fin 2) : PlanarState k alpha :=
  (physicalCoordinates R hk).equiv (PhysicalFrameGeometry.polynomialRoot R.geometry
    R.traceGeometry (receiverPhysicalCoordinatePolynomial hk i))

def cornerAffine : Module.End ℝ (PlanarState k alpha) :=
  (cornerX hk).smulRight (receiverMaterialChildSlope p • R.cornerCoordinate hk 0) +
  (cornerY hk).smulRight (receiverMaterialChildSlope p • R.cornerCoordinate hk 1)

def cornerKappa (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) : PlanarState k alpha :=
  receiverInnerState hk hsg (receiverFibreProjection hk hsg (R.receiverStationaryLoad hk)
    (R.receiverStationaryLoad_nonnegative hk)
    (receiverCornerRepresentative hk hsg receiverSourceCornerValue))

private theorem scale_combination {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (L : Z →ₗ[ℝ] Z) (a b : Module.Dual ℝ Z) (w : Z) (c d : ℝ) (x y z : Z) :
    a w • d • L x + b w • d • L y + -c • L z =
      L ((a.smulRight (d • x) + b.smulRight (d • y)) w - c • z) := by
  simp only [LinearMap.add_apply,LinearMap.smulRight_apply,
    map_neg,map_add,map_smul,neg_smul,sub_eq_add_neg]

set_option synthInstance.maxHeartbeats 100000 in
private theorem corner_normalized (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (w : VelocityTrialInput k alpha) :
    R.normalizedReceiverCondensation hk hsg (cornerLift hk hsg w) =
      cornerX hk w.1 • R.receiverAffineBoundaryResponse hk hsg 0 +
      cornerY hk w.1 • R.receiverAffineBoundaryResponse hk hsg 1 +
      -(cornerRow hk p w) • R.normalizedReceiverCondensation hk hsg
        (receiverCornerRepresentative hk hsg (receiverCornerModeValue p.eta 3)) := by
  have heta : 1 + p.eta ≠ 0 := ne_of_gt (by linarith [R.positive.eta_pos])
  obtain ⟨hx,hy,hg⟩ := corner_coefficients hk heta w
  change R.normalizedReceiverCondensation hk hsg
    (receiverCornerRepresentative hk hsg (cornerValues hk p w)) = _
  rw [receiverCornerRepresentative_modes hk hsg heta, map_sum]
  simp only [map_smul,Fin.sum_univ_four]
  rw [R.normalizedReceiverCondensation_constant_mode hk hsg,smul_zero,zero_add,hx,hy,hg]
  rfl

private theorem corner_response (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 2) :
    R.receiverAffineBoundaryResponse hk hsg i =
      receiverMaterialChildSlope p • shortScale p.u (R.cornerCoordinate hk i) :=
  R.receiverAffineBoundaryResponse_eq hk hsg i

private theorem corner_source (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    R.normalizedReceiverCondensation hk hsg
        (receiverCornerRepresentative hk hsg (receiverCornerModeValue p.eta 3)) =
      shortScale p.u (R.cornerKappa hk hsg) := rfl

private theorem corner_combination (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (w : VelocityTrialInput k alpha) :
    cornerX hk w.1 • receiverMaterialChildSlope p • shortScale p.u (R.cornerCoordinate hk 0) +
    cornerY hk w.1 • receiverMaterialChildSlope p • shortScale p.u (R.cornerCoordinate hk 1) +
    -(cornerRow hk p w) • shortScale p.u (R.cornerKappa hk hsg) =
      shortScale p.u (R.cornerAffine hk w.1 - cornerRow hk p w • R.cornerKappa hk hsg) :=
  scale_combination (Z := PlanarState k alpha) (shortScale p.u)
    (cornerX hk) (cornerY hk) w.1 (cornerRow hk p w)
    (receiverMaterialChildSlope p) (R.cornerCoordinate hk 0) (R.cornerCoordinate hk 1)
    (R.cornerKappa hk hsg)

theorem cornerLift_split (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (w : VelocityTrialInput k alpha) :
    receiverInnerState hk hsg (receiverFibreProjection hk hsg (R.receiverStationaryLoad hk)
      (R.receiverStationaryLoad_nonnegative hk) (cornerLift hk hsg w)) =
      R.cornerAffine hk w.1 - cornerRow hk p w • R.cornerKappa hk hsg := by
  have hinj : Function.Injective (shortScale p.u (k := k) (alpha := alpha)) :=
    (show Function.LeftInverse (shortScaleInv p.u) (shortScale p.u (k := k) (alpha := alpha))
      from fun x => (shortScale_inverse p.u R.positive.u_pos x).2).injective
  apply hinj
  change R.normalizedReceiverCondensation hk hsg (cornerLift hk hsg w) = _
  rw [R.corner_normalized hk hsg w,R.corner_response hk hsg 0,R.corner_response hk hsg 1,
    R.corner_source hk hsg]
  exact R.corner_combination hk hsg w

private theorem cornerDerivative_coordinate (i : Fin 2) (e : Fin 4) (t : ℝ) :
    lineValue (lineDerivative (physicalTrialEdgeTrace hk (R.cornerCoordinate hk i) e)) t =
      ofPoint (parent p.u (edgeVertices e 1)) i - ofPoint (parent p.u (edgeVertices e 0)) i := by
  let a := ofPoint (parent p.u (edgeVertices e 0)) i
  let b := ofPoint (parent p.u (edgeVertices e 1)) i
  let c := R.traceGeometry.anchor.val i
  have he : physicalTrialEdgeTrace hk (R.cornerCoordinate hk i) e =
      lineEndpointAffine hk (a-c) (b-c) := by
    apply linePolynomial_eq_of_Icc
    intro s hs
    unfold physicalTrialEdgeTrace cornerCoordinate
    rw [← (physicalCoordinates R hk).wholeEdge _ _ s hs, LinearEquiv.symm_apply_apply]
    change edgePoint p e s i - c = a-c+(b-c-(a-c))*s
    change (1-s)*a+s*b-c = _
    ring
  rw [he]
  apply (lineValue_hasDerivAt _ _).unique
  change HasDerivAt (fun s => a-c+(b-c-(a-c))*s) (b-a) t
  have h := ((hasDerivAt_id' t).const_mul (b-c-(a-c))).const_add (a-c)
  simpa only [mul_one, sub_sub_sub_cancel_right] using h

/-- The trace is taken on the complete state. Both columns are genuine
anchored coordinate functions on the physical parent. -/
theorem cornerAffine_trace :
    coefficientTrace (X := PlanarState k alpha) (R.cornerAffine hk) =
      -p.u*(1-alpha)*(1-2*p.eta)*(1-p.zeta) := by
  have hf (i : Fin 2) : cornerF hk (R.cornerCoordinate hk i) =
      ofPoint (parent p.u 2) i - ofPoint (parent p.u 1) i :=
    R.cornerDerivative_coordinate hk i 0 1
  have hb (i : Fin 2) : cornerB hk (R.cornerCoordinate hk i) =
      ofPoint (parent p.u 3) i - ofPoint (parent p.u 2) i :=
    R.cornerDerivative_coordinate hk i 3 0
  rw [cornerAffine,coefficientTrace_add,coefficientTrace_smulRight,coefficientTrace_smulRight,
    map_smul,map_smul]
  simp only [cornerX,cornerY,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    smul_eq_mul,hf,hb,receiverMaterialChildSlope]
  norm_num [ofPoint,parent_coord1,parent_coord2,parent_coord3]
  ring

end PhysicalModel
end RitzPk.Completion.Planar
