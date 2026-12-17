import RitzPk.Completion.Planar.SourceMidpointCoercivity
import RitzPk.Completion.Planar.VelocityTrialEnergy
import RitzPk.Completion.Planar.VelocityTrialInput
import RitzPk.Completion.Planar.MidpointStrip

/-! Linear optimal lift on the four source-cut strips. The shear term is
added after refining the calibrated mismatch field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
variable {k : ℕ} {alpha : ℝ} {p : Parameters}

private def refinedLinear (hk : 0 < k) :
    totalDegreeSpace 1 k →ₗ[ℝ] sourceRefinedSubmodule k where
  toFun q := sourceRefinedPack (midpointToRecovered (midpointRefinement k (recoveredStripLift hk q))
    (midpointRefinement_bottom _ (recoveredStripLift_bottom hk q)))
  map_add' q r := by
    apply Subtype.ext
    change (midpointRefinement k (recoveredStripLift hk (q+r))).val = _
    rw [map_add,map_add]
    rfl
  map_smul' a q := by
    apply Subtype.ext
    change (midpointRefinement k (recoveredStripLift hk (a • q))).val = _
    rw [map_smul,map_smul]
    rfl

private def shearLinear (hk : 0 < k) (a w : ℝ) (e : Fin 4) :
    totalDegreeSpace 1 k →ₗ[ℝ] sourceRefinedSubmodule k where
  toFun q := ⟨fun j => sourceMidpointCorrection hk a w e j q,by
    constructor
    · intro t _
      rw [sourceMidpointCorrection_value,sourceMidpointShear_bottom]
      ring
    · intro j t ht
      rw [sourceMidpointCorrection_value,sourceMidpointCorrection_value,sourceMidpointShear_joint]⟩
  map_add' q r := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext x
    let b := a*x 1 + sourceMidpointShear w e j x
    change b * ((lineDerivativeLinear k) (q+r)).val (horizontalLinear x) =
      b * ((lineDerivativeLinear k) q).val (horizontalLinear x) +
      b * ((lineDerivativeLinear k) r).val (horizontalLinear x)
    rw [map_add,← mul_add]
    rfl
  map_smul' c q := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext x
    let b := a*x 1 + sourceMidpointShear w e j x
    change b * ((lineDerivativeLinear k) (c • q)).val (horizontalLinear x) =
      c * (b * ((lineDerivativeLinear k) q).val (horizontalLinear x))
    rw [map_smul,mul_left_comm c b]
    rfl

private def edgeLift (hk : 0 < k) (a w : ℝ) (e : Fin 4) :
    (totalDegreeSpace 1 k × totalDegreeSpace 1 k) →ₗ[ℝ] SourceMidpointControl k :=
  (LinearMap.fst ℝ _ _).prod
    ((refinedLinear hk).comp (materialStripMismatchLinear hk a) +
      (shearLinear hk a w e).comp (LinearMap.fst ℝ _ _))

private theorem edgeLift_field (hk : 0 < k) (a w : ℝ) (e : Fin 4) (q d : totalDegreeSpace 1 k) :
    (edgeLift hk a w e (q,d)).2 =
      refinedLinear hk (materialStripMismatch hk a q d) + shearLinear hk a w e q := by
  change refinedLinear hk (materialStripMismatchLinear hk a (q,d)) + shearLinear hk a w e q = _
  rw [materialStripMismatchLinear_apply]

private theorem edgeLift_top (hk : 0 < k) (a w : ℝ) (e : Fin 4) (q d : totalDegreeSpace 1 k) :
    (sourceRefinedRecovered (edgeLift hk a w e (q,d)).2).top = linePolynomialOf d := by
  rw [edgeLift_field]
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono
  intro t ht
  rw [Set.mem_setOf_eq,RitzPk.Strip.RefinedField.top_eval,linePolynomialOf_eval]
  change ((recoveredStripLift hk (materialStripMismatch hk a q d)).val 1).val (stripPoint t 1) +
    (sourceMidpointCorrection hk a w e 3 q).val (stripPoint t 1) = _
  rw [recoveredStripLift_top hk _ t ⟨ht.1.le,ht.2.le⟩,materialStripMismatch_value,
    sourceMidpointCorrection_value,sourceMidpointShear_top]
  ring

private theorem edgeLift_energy (hk : 0 < k) (edge D : E 2) (hED : planeCross edge D ≠ 0)
    (w : ℝ) (e : Fin 4) (q d : totalDegreeSpace 1 k) :
    sourceMidpointLeadingEnergy edge D w e q
      (sourceRefinedRecovered (edgeLift hk (collarGeometricCenter edge D) w e (q,d)).2) =
      collarMinimumEnergy hk edge D q d := by
  let a := collarGeometricCenter edge D
  let r := materialStripMismatch hk a q d
  have h : sourceMidpointCorrected hk a w e q
      (sourceRefinedRecovered (edgeLift hk a w e (q,d)).2) =
      sourceRefinedRecovered (refinedLinear hk r) := by
    rw [edgeLift_field]
    apply sourceRefinedField_ext
    funext j
    exact add_sub_cancel_right ((refinedLinear hk r).val j) (sourceMidpointCorrection hk a w e j q)
  rw [sourceMidpointLeadingEnergy_corrected hk edge D hED,h]
  exact congrArg (fun z => collarGeometricHeight edge D * lineL2Pair (lineDerivative q)
    (lineDerivative q) + (collarGeometricHeight edge D)⁻¹ * z) (midpointNormalPair_calibrated hk r)

/-- The input consists of an independent root, velocity, and raw common constant. -/
def normalLift (hk : 0 < k) (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    VelocityTrialInput k alpha →ₗ[ℝ] SourceMidpointControl k :=
  (edgeLift hk (collarGeometricCenter (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e)) (RitzPk.PlanarGeometry.cutWeight alpha p.eta) e).comp
    (((literalCollarTraceLinear hk alpha e).comp velocityInputRoot).prod
      ((literalCollarPolynomialLinear k e).comp
        (((physicalTrialEdgeTraceLinear hk alpha e).comp velocityInputVelocity)+
          (lineConstantLinear k).comp velocityInputCommon)))

theorem normalLift_root (hk : 0 < k) (p : Parameters) (e : Fin 4)
    (x v : PlanarState k alpha) (c : ℝ) :
    (normalLift hk alpha p e (x,v,c)).1 = literalCollarTrace hk x e := rfl

theorem normalLift_top (hk : 0 < k) (p : Parameters) (e : Fin 4)
    (x v : PlanarState k alpha) (c : ℝ) :
    (sourceRefinedRecovered (normalLift hk alpha p e (x,v,c)).2).top =
      linePolynomialOf (velocityLiteralEdge hk v c e) :=
  edgeLift_top hk (collarGeometricCenter (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e)) (RitzPk.PlanarGeometry.cutWeight alpha p.eta)
      e (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e)

theorem normalLift_cell (hk : 0 < k) (p : Parameters) (e j : Fin 4)
    (x v : PlanarState k alpha) (c t y : ℝ) :
    ((normalLift hk alpha p e (x,v,c)).2.val j).val (stripPoint t y) =
      ((recoveredStripLift hk (materialStripMismatch hk (collarGeometricCenter
        (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
          (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e))).val
            (midpointParentCell j)).val (stripPoint t y) +
      (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e) * y +
        sourceMidpointShear (RitzPk.PlanarGeometry.cutWeight alpha p.eta) e j (stripPoint t y)) *
          lineValue (lineDerivative (literalCollarTrace hk x e)) t := by
  change ((edgeLift hk (collarGeometricCenter (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e)) (RitzPk.PlanarGeometry.cutWeight alpha p.eta) e
      (literalCollarTrace hk x e,velocityLiteralEdge hk v c e)).2.val j).val (stripPoint t y) = _
  rw [edgeLift_field]
  rfl

theorem normalLift_energy (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (c : ℝ) :
    (∑ e : Fin 4, sourceMidpointLeadingEnergy (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) (RitzPk.PlanarGeometry.cutWeight alpha p.eta)
      e (normalLift hk alpha p e (x,v,c)).1
        (sourceRefinedRecovered (normalLift hk alpha p e (x,v,c)).2)) =
      velocityCollarMinimumTotal hk p x v c := by
  apply Finset.sum_congr rfl
  intro e _
  exact edgeLift_energy hk _ _ (literalCollar_cross_nonzero hp e)
    (RitzPk.PlanarGeometry.cutWeight alpha p.eta) e (literalCollarTrace hk x e)
    (velocityLiteralEdge hk v c e)

end RitzPk.Completion.Planar
end
