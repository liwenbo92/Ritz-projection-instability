import RitzPk.Completion.Planar.ReceiverFields

/-!
# Identification with the original physical model's receiver

Restrict an arbitrary complete physical gauge field to the literal eight
receiver cells. The full inner coordinate is proved equal to the
original PhysicalModel child map, using its actual cell incidence and
whole-edge coordinate equivalence. This prevents the separate receiver
minimization from silently using a different child trace or anchor.

-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p)

def receiverRestriction (k : ℕ) :
    R.geometry.Gauge R.traceGeometry k →ₗ[ℝ] ReceiverFields k alpha p where
  toFun U := ⟨fun i => U.val.val (R.frameIndex (receiverFrameIndex i)),by
    intro i j z hi hj
    apply U.val.property
    · rwa [R.frameCells_eq]
    · rwa [R.frameCells_eq]⟩
  map_add' U V := rfl
  map_smul' c U := rfl

theorem receiverRestriction_energy (U : R.geometry.Gauge R.traceGeometry k) :
    matchedEnergy (R.receiverRestriction k U) (R.receiverRestriction k U)=
      ∑ i : Fin 8, ∫ z in frameTriangle alpha p (receiverFrameIndex i),
        ‖gradient (U.val.val (R.frameIndex (receiverFrameIndex i))).val z‖^2 := by
  simp only [matchedEnergy,real_inner_self_eq_norm_sq] <;> rfl

theorem receiverRestriction_raw_edge
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    lineValue (receiverInnerRawTrace k alpha p (R.receiverRestriction k U) e) t=
      R.geometry.rawChild R.traceGeometry k (R.childIndex 1) U
        ⟨edgePoint p e t,R.edge_mem e t ht⟩ := by
  let y : R.geometry.Boundary := ⟨edgePoint p e t,R.edge_mem e t ht⟩
  have hi := R.traceGeometry.childIncident (R.childIndex 1) y
  have hpoint : (R.geometry.child (R.childIndex 1)).apply y.val=
      trialReceiverChildPoint alpha p e t := trialModel_receiver_edge R e t
  rw [receiverInnerRawTrace_value]
  change (U.val.val (R.frameIndex (receiverFrameIndex (receiverInnerEdgeOwner e)))).val
    (trialReceiverChildPoint alpha p e t)=
      (U.val.val (R.traceGeometry.childCell (R.childIndex 1) y)).val
        ((R.geometry.child (R.childIndex 1)).apply y.val)
  rw [hpoint]
  apply U.val.property
  · rw [R.frameCells_eq]
    exact receiverInner_owner_contains hsg e t ht
  · rwa [hpoint] at hi

theorem receiverRestriction_inner_anchor
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) :
    receiverInnerAnchor k alpha p (R.receiverRestriction k U)=
      R.geometry.rawChild R.traceGeometry k (R.childIndex 1) U R.traceGeometry.anchor := by
  change lineValue (receiverInnerRawTrace k alpha p (R.receiverRestriction k U) 0) alpha=_
  rw [R.receiverRestriction_raw_edge hsg U 0 alpha R.alpha_mem_unit]
  rw [show (⟨edgePoint p 0 alpha,R.edge_mem 0 alpha R.alpha_mem_unit⟩ :
       R.geometry.Boundary) = R.traceGeometry.anchor from Subtype.ext R.anchor_eq.symm]

/-- The whole inner coordinate is exactly the original response child,
including the same common anchor and every higher-degree coefficient. -/
theorem receiverRestriction_innerState (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) :
    receiverInnerState hk hsg (R.receiverRestriction k U)=
      (physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 1) U) := by
  let z := (physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 1) U)
  have hfull : receiverInnerFullTrace hsg (R.receiverRestriction k U)=planarTraceOfState hk z := by
    apply edgePolynomial_ext
    intro e
    apply linePolynomial_eq_of_Icc
    intro t ht
    have hcoord := (physicalCoordinates R hk).wholeEdge z e t ht
    dsimp [z] at hcoord
    rw [LinearEquiv.symm_apply_apply] at hcoord
    rw [receiverInnerFullTrace_edge]
    change lineValue (receiverInnerRawTrace k alpha p (R.receiverRestriction k U) e) t-
      receiverInnerAnchor k alpha p (R.receiverRestriction k U)=_
    rw [R.receiverRestriction_raw_edge hsg U e t ht,R.receiverRestriction_inner_anchor hsg U]
    exact hcoord
  change (planarTraceLinearEquiv hk) (receiverInnerFullTrace hsg (R.receiverRestriction k U))=z
  rw [hfull]
  exact (planarTraceLinearEquiv hk).apply_symm_apply z

end PhysicalModel
end RitzPk.Completion.Planar
