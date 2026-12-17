import V09Audit.NormalRadial
import V09Audit.CornerExpansion
import RitzPk.Completion.Planar.ReceiverBoundaryTracking

/-! The four complete side polynomials induced by the minimizing strip
deviations agree with the exterior trace of the physical corner lift. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar.Material
open RitzMain.Analysis.Sobolev Set RitzPk.PlanarGeometry

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverSides (k : ℕ) :
    (Fin 4 → SourceMidpointControl k) →ₗ[ℝ] (Fin 4 → totalDegreeSpace 1 k) :=
  LinearMap.pi fun e => (receiverBoundaryMidpointTrace k e).comp
    ((sourceMidpointCellLinear k (receiverBoundaryMidpointCell e)).comp
      (LinearMap.proj (receiverBoundaryMidpointEdge e)))

theorem receiverSides_eval (z : Fin 4 → SourceMidpointControl k) (e : Fin 4) (t : ℝ) :
    lineValue (receiverSides k z e) t =
      ((z (receiverBoundaryMidpointEdge e)).2.val (receiverBoundaryMidpointCell e)).val
        (receiverBoundaryMidpointPoint e t) :=
  receiverBoundaryMidpointTrace_value _ _ _

theorem normalLift_receiverSides (hk : 0 < k) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (w : VelocityTrialInput k alpha) :
    receiverSides k (fun e => normalLift hk alpha p e w) =
      receiverExteriorTrace k alpha p (cornerLift hk hsg w) := by
  rcases w with ⟨x,v,c⟩
  have hv := velocityLiteralEdge_radial hk v c 2
  change lineValue (velocityLiteralEdge hk v c 0) 1 = lineValue (velocityLiteralEdge hk v c 3) 0 at hv
  funext e
  apply linePolynomial_eq_of_Icc
  intro t ht
  rw [receiverSides_eval,cornerLift_exterior,lineEndpointAffine_value,cornerValues_apply]
  have h0 := ht.1
  have h1 := ht.2
  have mem₀ : 1-t/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith
  have mem₁ : (1-t)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith
  have mem₂ : t/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith
  have mem₃ : (1+t)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith
  have ee : (0:Fin 4) + 1 = 1 := rfl
  have ef : (1:Fin 4) + 1 = 2 := rfl
  have eg : (2:Fin 4) + 1 = 3 := rfl
  have eh : (3:Fin 4) + 1 = 0 := rfl
  fin_cases e
  · change ((normalLift hk alpha p 0 (x,v,c)).2.val 3).val (stripPoint 1 (1-t/2)) = _
    rw [normalLift_right hk p 0 3 rfl x v c _ mem₀]
    simp [sourceMidpointShear,sourceMidpointShearConstant,sourceMidpointShearT,
      sourceMidpointShearR,stripPoint,ee]
    ring
  · change ((normalLift hk alpha p 0 (x,v,c)).2.val 2).val (stripPoint 1 ((1-t)/2)) = _
    rw [normalLift_right hk p 0 2 rfl x v c _ mem₁]
    simp [sourceMidpointShear,sourceMidpointShearConstant,sourceMidpointShearT,
      sourceMidpointShearR,stripPoint,Matrix.cons_val_two,ef]
    ring
  · change ((normalLift hk alpha p 3 (x,v,c)).2.val 0).val (stripPoint 0 (t/2)) = _
    rw [normalLift_left hk p 3 0 rfl x v c _ mem₂,← hv]
    simp [sourceMidpointShear,sourceMidpointShearConstant,sourceMidpointShearT,
      sourceMidpointShearR,stripPoint,Matrix.cons_val_two,eg]
    ring
  · change ((normalLift hk alpha p 3 (x,v,c)).2.val 1).val (stripPoint 0 ((1+t)/2)) = _
    rw [normalLift_left hk p 3 1 rfl x v c _ mem₃,← hv]
    simp [sourceMidpointShear,sourceMidpointShearConstant,sourceMidpointShearT,
      sourceMidpointShearR,stripPoint,Matrix.cons_val_two,eh]
    ring

end RitzPk.Completion.Planar.Material
