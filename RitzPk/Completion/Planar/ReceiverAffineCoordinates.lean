import RitzPk.Completion.Planar.ReceiverAffineHarmonic
import RitzPk.Completion.Planar.ReceiverMaterialEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverInverseCoordinate (b : E 2) (a : ℝ) : Fin 2 → E 2 →ᵃ[ℝ] ℝ :=
  ![AffineMap.const ℝ (E 2) ((b 0-b 1)/(2*a))+
      ((2*a)⁻¹ • (traceCoordinate (1 : Fin 2)-traceCoordinate (0 : Fin 2))).toAffineMap,
    AffineMap.const ℝ (E 2) ((b 0+b 1)/(2*a))+
      (-(2*a)⁻¹ • (traceCoordinate (0 : Fin 2)+traceCoordinate (1 : Fin 2))).toAffineMap]

theorem receiverInverseCoordinate_similarity (b : E 2) {a : ℝ} (ha : a≠0)
    (i : Fin 2) (z : E 2) :
    receiverInverseCoordinate b a i (receiverSimilarityPoint b a z)=z i := by
  fin_cases i <;>
    simp [receiverInverseCoordinate,receiverSimilarityPoint,traceCoordinate,
      stripPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  all_goals field_simp [ha] <;> ring

theorem receiverPlacement_similarity (alpha : ℝ) (p : Parameters)
    (z : RitzPk.PlanarGeometry.Point) :
    ofPoint (placement alpha p.u p.eta p.epsilon z)=
      receiverSimilarityPoint (receiverMaterialOffset alpha p)
        (receiverMaterialRatio alpha p) (ofPoint z) := by
  ext i
  fin_cases i <;>
    simp [receiverSimilarityPoint,receiverMaterialOffset,receiverMaterialRatio,
      placement,receiverJ,receiverOuter,ofPoint,stripPoint,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

def receiverMaterialCoordinateAffine (alpha : ℝ) (p : Parameters) (i : Fin 2) :
    E 2 →ᵃ[ℝ] ℝ :=
  receiverInverseCoordinate (receiverMaterialOffset alpha p) (receiverMaterialRatio alpha p) i

def receiverMaterialPolynomial (hk : 0<k) (alpha : ℝ) (p : Parameters) (i : Fin 2) :
    totalDegreeSpace 2 k :=
  receiverAffinePolynomial hk (receiverMaterialCoordinateAffine alpha p i)

def receiverPhysicalCoordinatePolynomial (hk : 0<k) (i : Fin 2) :
    totalDegreeSpace 2 k :=
  receiverAffinePolynomial hk (traceCoordinate i).toAffineMap

def receiverMaterialChildSlope (p : Parameters) : ℝ := (1-p.zeta)*(1-2*p.eta)

def receiverMaterialChildOffset (p : Parameters) : E 2 :=
  (1-p.zeta) • ofPoint (11*p.eta/4,-p.eta/4)+
    p.zeta • ofPoint (receiverCentroid p.u p.eta)

theorem receiverChild_coordinate (p : Parameters) (i : Fin 2) (v : Fin 4) :
    (ofPoint (receiverChild p.u p.eta p.zeta v)) i=
      receiverMaterialChildSlope p*(ofPoint (parent p.u v)) i+
        receiverMaterialChildOffset p i := by
  fin_cases i <;>
    simp [receiverChild,receiverUnshrunk,receiverMaterialChildSlope,
      receiverMaterialChildOffset,ofPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0<k)

include R in
theorem receiverMaterialRatio_ne_zero : receiverMaterialRatio alpha p≠0 := by
  unfold receiverMaterialRatio
  exact div_ne_zero (mul_ne_zero
    (mul_ne_zero R.positive.epsilon_pos.ne' R.positive.u_pos.ne')
    (by linarith [R.positive.alpha_lt] : 1-alpha≠0)) (by norm_num)

include R in
theorem receiverMaterialCoordinate_placement (i : Fin 2) (z : RitzPk.PlanarGeometry.Point) :
    receiverMaterialCoordinateAffine alpha p i
      (ofPoint (placement alpha p.u p.eta p.epsilon z))=(ofPoint z) i := by
  rw [receiverPlacement_similarity]
  exact receiverInverseCoordinate_similarity _ R.receiverMaterialRatio_ne_zero i (ofPoint z)

include R in
theorem receiverMaterialCoordinate_outer (i : Fin 2) (e : Fin 4) :
    receiverMaterialCoordinateAffine alpha p i (receiverSourceVertex alpha p e)=
      (ofPoint (receiverOuter p.eta e)) i := by
  rw [receiverSourceVertex_eq_placement,R.receiverMaterialCoordinate_placement]

include R in
theorem receiverMaterialCoordinate_child (i : Fin 2) (v : Fin 4) :
    receiverMaterialCoordinateAffine alpha p i (receiverInnerVertex alpha p v)=
      receiverMaterialChildSlope p*(ofPoint (parent p.u v)) i+
        receiverMaterialChildOffset p i := by
  change receiverMaterialCoordinateAffine alpha p i
    (ofPoint (placement alpha p.u p.eta p.epsilon
      (receiverChild p.u p.eta p.zeta v)))=_
  rw [R.receiverMaterialCoordinate_placement,receiverChild_coordinate]

/-- The identity uses the actual PhysicalModel child map on each whole
original parent edge. It is not inferred from pointwise corner values. -/
theorem receiverMaterialCoordinate_child_edge (i : Fin 2) (e : Fin 4) (t : ℝ) :
    receiverMaterialCoordinateAffine alpha p i
      ((R.geometry.child (R.childIndex 1)).apply (edgePoint p e t))=
      receiverMaterialChildSlope p*(edgePoint p e t) i+receiverMaterialChildOffset p i := by
  rw [trialModel_receiver_edge]
  have hline : trialReceiverChildPoint alpha p e t=
      AffineMap.lineMap (receiverInnerVertex alpha p (edgeVertices e 0))
        (receiverInnerVertex alpha p (edgeVertices e 1)) t := by
    simp only [trialReceiverChildPoint,receiverInnerVertex,AffineMap.lineMap_apply_module]
  rw [hline,AffineMap.apply_lineMap,R.receiverMaterialCoordinate_child,
    R.receiverMaterialCoordinate_child,AffineMap.lineMap_apply_ring]
  simp only [edgePoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

/-- The complete physical child trace of material coordinate i is the
scaled complete parent coordinate trace, with the same actual anchor. -/
theorem receiverMaterialPolynomial_childTrace (i : Fin 2) :
    (R.response k hk).child (R.childIndex 1)
      (PhysicalFrameGeometry.polynomialGauge R.geometry R.traceGeometry
        (receiverMaterialPolynomial hk alpha p i))=
      receiverMaterialChildSlope p •
        PhysicalFrameGeometry.polynomialRoot R.geometry R.traceGeometry
          (receiverPhysicalCoordinatePolynomial hk i) := by
  apply Subtype.ext
  funext y
  let f := receiverMaterialCoordinateAffine alpha p i
  change (f ((R.geometry.child (R.childIndex 1)).apply y.val)-f R.traceGeometry.anchor.val)-
    (f ((R.geometry.child (R.childIndex 1)).apply R.traceGeometry.anchor.val)-
      f R.traceGeometry.anchor.val)=
    receiverMaterialChildSlope p*(y.val i-R.traceGeometry.anchor.val i)
  calc
    _ = f ((R.geometry.child (R.childIndex 1)).apply y.val)-
        f ((R.geometry.child (R.childIndex 1)).apply R.traceGeometry.anchor.val) := by ring
    _ = _ := by
      obtain ⟨e,t,ht,he⟩ := R.edge_cover y
      change receiverMaterialCoordinateAffine alpha p i
          ((R.geometry.child (R.childIndex 1)).apply y.val)-
        receiverMaterialCoordinateAffine alpha p i
          ((R.geometry.child (R.childIndex 1)).apply R.traceGeometry.anchor.val)=_
      rw [← he,R.anchor_eq,R.receiverMaterialCoordinate_child_edge,
        R.receiverMaterialCoordinate_child_edge]
      ring

include R in
/-- Exact equality of the four full exterior polynomials, not a corner
interpolation replacement for a general degree-k exterior field. -/
theorem receiverAffineBoundary_material_trace
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 2) :
    receiverExteriorTrace k alpha p
      (receiverCornerRepresentative hk hsg
        (receiverCornerModeValue p.eta ⟨i.val+1,by omega⟩))=
      receiverExteriorTrace k alpha p
        (globalPolynomialMatched
          (fun j : Fin 8 => frameTriangle alpha p (receiverFrameIndex j))
          (receiverMaterialPolynomial hk alpha p i)) := by
  funext e
  apply lineValue_injective
  funext t
  rw [receiverCornerRepresentative_exterior,receiverExteriorTrace_value]
  change lineValue (lineEndpointAffine hk
      (receiverCornerModeValue p.eta ⟨i.val+1,by omega⟩ e)
      (receiverCornerModeValue p.eta ⟨i.val+1,by omega⟩ (e+1))) t=
    receiverMaterialCoordinateAffine alpha p i (receiverSourceEdgePoint alpha p e t)
  have hline : receiverSourceEdgePoint alpha p e t=
      AffineMap.lineMap (receiverSourceVertex alpha p e)
        (receiverSourceVertex alpha p (e+1)) t := by
    simp only [receiverSourceEdgePoint,AffineMap.lineMap_apply_module]
  rw [hline,AffineMap.apply_lineMap,R.receiverMaterialCoordinate_outer,
    R.receiverMaterialCoordinate_outer,AffineMap.lineMap_apply_ring]
  fin_cases i <;>
    simp [receiverCornerModeValue,ofPoint,lineEndpointAffine,lineValue,linePoint,
      PiLp.smul_apply,smul_eq_mul] <;> ring

/-- Both columns in the existing satellite affine part are exactly
physical affine harmonic columns of the actual stationary response. -/
theorem receiverAffineBoundaryResponse_eq
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 2) :
    R.receiverAffineBoundaryResponse hk hsg i=
      receiverMaterialChildSlope p • R.normalizedTrace hk
        (PhysicalFrameGeometry.polynomialRoot R.geometry R.traceGeometry
          (receiverPhysicalCoordinatePolynomial hk i)) := by
  unfold receiverAffineBoundaryResponse
  rw [R.normalizedReceiverCondensation_exterior_congr hk hsg _ _
    (R.receiverAffineBoundary_material_trace hk hsg i)]
  rw [R.normalizedReceiverCondensation_global_harmonic hk hsg
    (receiverMaterialPolynomial hk alpha p i)
    (receiverAffinePolynomial_harmonic hk (receiverMaterialCoordinateAffine alpha p i)),
    R.receiverMaterialPolynomial_childTrace hk i,map_smul]

end PhysicalModel
end RitzPk.Completion.Planar
