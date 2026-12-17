import V09Audit.NormalLift

/-! Compatibility of the calibrated lift on the original ten retained
cells and the three ordinary interfaces. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar.Material
open RitzMain.Analysis.Sobolev Set RitzPk.PlanarGeometry

variable {k : ℕ} {alpha : ℝ}

def SameOwner (z : Fin 4 → SourceMidpointControl k) : Prop :=
  ∀ e i j, sourceMidpointOwner e i = sourceMidpointOwner e j → (z e).2.val i = (z e).2.val j

def Radial (z : Fin 4 → SourceMidpointControl k) : Prop :=
  ∀ j : Fin 4, j ≠ 2 → ∀ r ∈ Icc (0:ℝ) 1,
    ((z (radialRightEdge j)).2.val 3).val (stripPoint 1 r) =
      ((z (radialLeftEdge j)).2.val 0).val (stripPoint 0 r)

private theorem same_shear (w : ℝ) (e i j : Fin 4)
    (h : sourceMidpointOwner e i = sourceMidpointOwner e j) :
    sourceMidpointShear w e i = sourceMidpointShear w e j := by
  fin_cases e <;> fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd h (by decide)

theorem normalLift_sameOwner (hk : 0 < k) (p : Parameters) (w : VelocityTrialInput k alpha) :
    SameOwner (fun e => normalLift hk alpha p e w) := by
  rcases w with ⟨x,v,c⟩
  intro e i j h
  have hm : midpointParentCell i = midpointParentCell j := by
    rw [← sourceMidpointOwner_cell e i,h,sourceMidpointOwner_cell]
  apply Subtype.ext
  funext z
  change ((normalLift hk alpha p e (x,v,c)).2.val i).val z =
    ((normalLift hk alpha p e (x,v,c)).2.val j).val z
  rw [← stripPoint_coordinates z, normalLift_cell, normalLift_cell, hm, same_shear _ e i j h]

theorem normalLift_right (hk : 0 < k) (p : Parameters) (e j : Fin 4)
    (hj : midpointParentCell j = 1) (x v : PlanarState k alpha) (c r : ℝ)
    (hr : r ∈ Icc (0:ℝ) 1) :
    ((normalLift hk alpha p e (x,v,c)).2.val j).val (stripPoint 1 r) =
      r * lineValue (velocityLiteralEdge hk v c e) 1 +
      (r + sourceMidpointShear (cutWeight alpha p.eta) e j (stripPoint 1 r)) *
        lineValue (lineDerivative (literalCollarTrace hk x e)) 1 := by
  have hh (q : totalDegreeSpace 1 k) :
      ((recoveredStripLift hk q).val 1).val (stripPoint 1 r) = r * lineValue q 1 :=
    (recoveredFullStripLift k hk).shortRight q r hr
  rw [normalLift_cell,hj,hh,materialStripMismatch_value]
  ring

theorem normalLift_left (hk : 0 < k) (p : Parameters) (e j : Fin 4)
    (hj : midpointParentCell j = 0) (x v : PlanarState k alpha) (c r : ℝ)
    (hr : r ∈ Icc (0:ℝ) 1) :
    ((normalLift hk alpha p e (x,v,c)).2.val j).val (stripPoint 0 r) =
      r * lineValue (velocityLiteralEdge hk v c e) 0 +
      sourceMidpointShear (cutWeight alpha p.eta) e j (stripPoint 0 r) *
        lineValue (lineDerivative (literalCollarTrace hk x e)) 0 := by
  have hh (q : totalDegreeSpace 1 k) :
      ((recoveredStripLift hk q).val 0).val (stripPoint 0 r) = r * lineValue q 0 :=
    (recoveredFullStripLift k hk).shortLeft q r hr
  rw [normalLift_cell,hj,hh,materialStripMismatch_value]
  ring

private theorem radial_shear (j : Fin 4) (hj : j ≠ 2) (w r : ℝ) :
    sourceMidpointShear w (radialRightEdge j) 3 (stripPoint 1 r) = -r ∧
    sourceMidpointShear w (radialLeftEdge j) 0 (stripPoint 0 r) = 0 := by
  fin_cases j <;> first | exact absurd rfl hj | skip
  all_goals simp [sourceMidpointShear,sourceMidpointShearConstant,sourceMidpointShearT,
    sourceMidpointShearR,radialRightEdge,radialLeftEdge,stripPoint,Matrix.cons_val_two]

theorem normalLift_radial (hk : 0 < k) (p : Parameters) (w : VelocityTrialInput k alpha) :
    Radial (fun e => normalLift hk alpha p e w) := by
  rcases w with ⟨x,v,c⟩
  intro j hj r hr
  obtain ⟨hs,ht⟩ := radial_shear j hj (cutWeight alpha p.eta) r
  rw [normalLift_right hk p _ 3 rfl _ _ _ _ hr,normalLift_left hk p _ 0 rfl _ _ _ _ hr,
    hs,ht,velocityLiteralEdge_radial hk v c j]
  ring

end RitzPk.Completion.Planar.Material
