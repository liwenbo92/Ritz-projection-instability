import RitzPk.Completion.Planar.ReceiverControl
import RitzPk.Completion.Planar.ReceiverEnergy
import RitzPk.Completion.Planar.FullTrialEnergy

/-!
# Actual receiver replacement inside the unchanged eighteen-cell frame

Replace an arbitrary physical field's eight receiver polynomials by any
matched receiver field with the same four complete exterior traces.
The ten retained physical polynomials are unchanged. The actual finite
incidence certificate proves all mixed face matches. Root and central
child traces, and hence the original gauge, are preserved.

The exact bare and loaded energy decomposition then proves that the
restriction of an actual global minimizer is the complete local receiver
minimizer constructed above. No local-minimizer hypothesis is attached
to a global field without this replacement argument.

-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem receiverExteriorTrace_agreement (U V : ReceiverFields k alpha p)
    (hUV : receiverExteriorTrace k alpha p U=receiverExteriorTrace k alpha p V)
    (e : Fin 4) (z : E 2)
    (hz : z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))) :
    (U.val (receiverInteriorEdgeOwner e)).val z=
      (V.val (receiverInteriorEdgeOwner e)).val z := by
  obtain ⟨t,ht,rfl⟩ := receiverBoundaryFace_parameter alpha p e z hz
  have h := congrArg (fun q : ReceiverExterior k => lineValue (q e) t) hUV
  simpa only [receiverExteriorTrace_value] using h

namespace PhysicalModel
variable (R : PhysicalModel alpha p)

theorem receiverReplacement_mixed
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U))
    (i : Fin 10) (j : Fin 8) (z : E 2)
    (hi : z ∈ frameTriangle alpha p (retainedFrameIndex i))
    (hj : z ∈ frameTriangle alpha p (receiverFrameIndex j)) :
    (U.val.val (R.frameIndex (retainedFrameIndex i))).val z=(V.val j).val z := by
  obtain ⟨e,hsub⟩ := retained_receiver_pair_face i j
  have hcommon : z ∈ convexHull ℝ
      (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
        ((retainedFullLabels i ∩
          fullLabels (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex j)) :
            Finset (Fin 14)) : Set (Fin 14))) := by
    unfold retainedFullLabels
    rw [← frameTriangles_hull_inter hsg (retainedFrameIndex i) (receiverFrameIndex j)]
    exact ⟨hi,hj⟩
  have hface : z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2)) := by
    rw [receiverBoundaryFace_coe]
    exact convexHull_mono (Set.image_mono hsub) hcommon
  have howner := receiverExterior_owner_contains hsg e z hface
  calc
    _ = ((R.receiverRestriction k U).val (receiverInteriorEdgeOwner e)).val z := by
      apply U.val.property
      · rwa [R.frameCells_eq]
      · rwa [R.frameCells_eq]
    _ = (V.val (receiverInteriorEdgeOwner e)).val z :=
      receiverExteriorTrace_agreement _ V hV.symm e z hface
    _ = _ := V.property _ _ _ howner hj

def receiverReplacementPolynomial
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (i : Fin 18) : totalDegreeSpace 2 k :=
  if h : i.val < 10 then U.val.val (R.frameIndex (retainedFrameIndex ⟨i.val,h⟩))
  else V.val ⟨i.val-10,by omega⟩

@[simp] theorem receiverReplacementPolynomial_retained
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p) (i : Fin 10) :
    R.receiverReplacementPolynomial U V (retainedFrameIndex i)=
      U.val.val (R.frameIndex (retainedFrameIndex i)) := by
  simp [receiverReplacementPolynomial,retainedFrameIndex,i.isLt]

@[simp] theorem receiverReplacementPolynomial_receiver
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p) (i : Fin 8) :
    R.receiverReplacementPolynomial U V (receiverFrameIndex i)=V.val i := by
  have hi : ¬(receiverFrameIndex i).val < 10 := by dsimp [receiverFrameIndex]; omega
  unfold receiverReplacementPolynomial
  refine Eq.trans (dif_neg hi) ?_
  exact congrArg V.val (Fin.ext (by dsimp [receiverFrameIndex]; omega))

def receiverReplacementLiteralField
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) :
    matchedLocalPk (fun _ : Fin 18 => k) (frameTriangle alpha p) :=
  ⟨R.receiverReplacementPolynomial U V,by
    intro i j z hi hj
    rcases frameIndex_retained_or_receiver i with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases frameIndex_retained_or_receiver j with ⟨b,rfl⟩|⟨b,rfl⟩
    · simp only [receiverReplacementPolynomial_retained]
      apply U.val.property
      · rwa [R.frameCells_eq]
      · rwa [R.frameCells_eq]
    · simp only [receiverReplacementPolynomial_retained,receiverReplacementPolynomial_receiver]
      exact R.receiverReplacement_mixed hsg U V hV a b z hi hj
    · simp only [receiverReplacementPolynomial_retained,receiverReplacementPolynomial_receiver]
      exact (R.receiverReplacement_mixed hsg U V hV b a z hj hi).symm
    · simp only [receiverReplacementPolynomial_receiver]
      exact V.property a b z hi hj⟩

def receiverReplacementField
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) : R.geometry.Fields k :=
  ⟨fun i => (R.receiverReplacementLiteralField hsg U V hV).val (R.frameIndex.symm i),by
    intro i j z hi hj
    apply (R.receiverReplacementLiteralField hsg U V hV).property
    · rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
      exact hi
    · rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
      exact hj⟩

@[simp] theorem receiverReplacementField_retained
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) (i : Fin 10) :
    (R.receiverReplacementField hsg U V hV).val (R.frameIndex (retainedFrameIndex i))=
      U.val.val (R.frameIndex (retainedFrameIndex i)) := by
  change R.receiverReplacementPolynomial U V (R.frameIndex.symm (R.frameIndex (retainedFrameIndex i)))=_
  rw [R.frameIndex.symm_apply_apply,R.receiverReplacementPolynomial_retained]

@[simp] theorem receiverReplacementField_receiver
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) (i : Fin 8) :
    (R.receiverReplacementField hsg U V hV).val (R.frameIndex (receiverFrameIndex i))=V.val i := by
  change R.receiverReplacementPolynomial U V (R.frameIndex.symm (R.frameIndex (receiverFrameIndex i)))=_
  rw [R.frameIndex.symm_apply_apply,R.receiverReplacementPolynomial_receiver]

theorem receiverReplacementField_root_value
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) (y : R.geometry.Boundary) :
    ((R.receiverReplacementField hsg U V hV).val (R.traceGeometry.rootCell y)).val y.val=
      (U.val.val (R.traceGeometry.rootCell y)).val y.val := by
  obtain ⟨e,t,ht,hy⟩ := R.edge_cover y
  have ho : y.val ∈ R.geometry.cells (R.frameIndex (retainedFrameIndex (trialRootOwner e))) := by
    rw [R.frameCells_eq,← hy]
    exact trialRootOwner_mem alpha p e t ht
  calc
    _ = ((R.receiverReplacementField hsg U V hV).val
        (R.frameIndex (retainedFrameIndex (trialRootOwner e)))).val y.val :=
      (R.receiverReplacementField hsg U V hV).property _ _ _ (R.traceGeometry.rootIncident y) ho
    _ = (U.val.val (R.frameIndex (retainedFrameIndex (trialRootOwner e)))).val y.val := by
      rw [R.receiverReplacementField_retained]
    _ = _ := U.val.property _ _ _ ho (R.traceGeometry.rootIncident y)

def receiverReplacement
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) :
    R.geometry.Gauge R.traceGeometry k :=
  ⟨R.receiverReplacementField hsg U V hV,by
    change ((R.receiverReplacementField hsg U V hV).val
      (R.traceGeometry.rootCell R.traceGeometry.anchor)).val R.traceGeometry.anchor.val=0
    rw [R.receiverReplacementField_root_value]
    exact U.property⟩

theorem receiverReplacement_root (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) :
    (R.response k hk).root (R.receiverReplacement hsg U V hV)=(R.response k hk).root U := by
  apply Subtype.ext
  funext y
  exact R.receiverReplacementField_root_value hsg U V hV y

theorem receiverReplacement_raw_central
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) (y : R.geometry.Boundary) :
    R.geometry.rawChild R.traceGeometry k (R.childIndex 0) (R.receiverReplacement hsg U V hV) y=
      R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U y := by
  obtain ⟨e,t,ht,hy⟩ := R.edge_cover y
  have hpoint : (R.geometry.child (R.childIndex 0)).apply y.val=centralEdgePoint alpha p e t := by
    rw [← hy,trialModel_central_edge]
  have ho : (R.geometry.child (R.childIndex 0)).apply y.val ∈
      R.geometry.cells (R.frameIndex (retainedFrameIndex (trialCentralOwner e))) := by
    rw [R.frameCells_eq,hpoint]
    exact trialCentralOwner_mem alpha p e t ht
  change ((R.receiverReplacementField hsg U V hV).val
    (R.traceGeometry.childCell (R.childIndex 0) y)).val
      ((R.geometry.child (R.childIndex 0)).apply y.val)=_
  calc
    _ = ((R.receiverReplacementField hsg U V hV).val
        (R.frameIndex (retainedFrameIndex (trialCentralOwner e)))).val
          ((R.geometry.child (R.childIndex 0)).apply y.val) :=
      (R.receiverReplacementField hsg U V hV).property _ _ _
        (R.traceGeometry.childIncident (R.childIndex 0) y) ho
    _ = (U.val.val (R.frameIndex (retainedFrameIndex (trialCentralOwner e)))).val
        ((R.geometry.child (R.childIndex 0)).apply y.val) := by
      rw [R.receiverReplacementField_retained]
    _ = _ := U.val.property _ _ _ ho (R.traceGeometry.childIncident (R.childIndex 0) y)

theorem receiverReplacement_central_child (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) :
    (R.response k hk).child (R.childIndex 0) (R.receiverReplacement hsg U V hV)=
      (R.response k hk).child (R.childIndex 0) U := by
  apply Subtype.ext
  funext y
  change R.geometry.rawChild R.traceGeometry k (R.childIndex 0) (R.receiverReplacement hsg U V hV) y-
    R.geometry.rawChild R.traceGeometry k (R.childIndex 0) (R.receiverReplacement hsg U V hV)
      R.traceGeometry.anchor=_
  rw [R.receiverReplacement_raw_central,R.receiverReplacement_raw_central] <;> rfl

theorem receiverRestriction_replacement
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) :
    R.receiverRestriction k (R.receiverReplacement hsg U V hV)=V := by
  ext i z
  exact congrArg (fun q : totalDegreeSpace 2 k => q.val z)
    (R.receiverReplacementField_receiver hsg U V hV i)

def receiverRetainedEnergy (U : R.geometry.Gauge R.traceGeometry k) : ℝ :=
  ∑ i : Fin 10, ∫ z in frameTriangle alpha p (retainedFrameIndex i),
    ‖gradient (U.val.val (R.frameIndex (retainedFrameIndex i))).val z‖^2

theorem bare_receiver_split (hk : 0 < k) (U : R.geometry.Gauge R.traceGeometry k) :
    (R.response k hk).bare U U=R.receiverRetainedEnergy U+
      matchedEnergy (R.receiverRestriction k U) (R.receiverRestriction k U) := by
  have hsum : (R.response k hk).bare U U=
      ∑ i : Fin 18, ∫ z in frameTriangle alpha p i,
        ‖gradient (U.val.val (R.frameIndex i)).val z‖^2 := by
    change matchedEnergy U.val U.val=_
    simp only [matchedEnergy,real_inner_self_eq_norm_sq]
    apply Fintype.sum_equiv R.frameIndex.symm
    intro i
    rw [R.frameIndex.apply_symm_apply,← R.frameCells_eq,R.frameIndex.apply_symm_apply]
  rw [hsum,frameCellSum_split,R.receiverRestriction_energy] <;> rfl

theorem receiverRetainedEnergy_replacement
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) :
    R.receiverRetainedEnergy (R.receiverReplacement hsg U V hV)=R.receiverRetainedEnergy U := by
  unfold receiverRetainedEnergy
  apply Finset.sum_congr rfl
  intro i hi
  change (∫ z in frameTriangle alpha p (retainedFrameIndex i),
    ‖gradient ((R.receiverReplacementField hsg U V hV).val
      (R.frameIndex (retainedFrameIndex i))).val z‖^2)=_
  rw [R.receiverReplacementField_retained]

def receiverCoordinateAction (hk : 0 < k) (A : RealAction (R.geometry.Trace R.traceGeometry k)) :
    RealAction (PlanarState k alpha) := pullAction A (physicalCoordinates R hk).equiv.symm.toLinearMap

theorem loaded_receiver_split (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (R.geometry.Trace R.traceGeometry k))
    (U : R.geometry.Gauge R.traceGeometry k) :
    (R.response k hk).loaded A U U=R.receiverRetainedEnergy U+
      A ((R.response k hk).child (R.childIndex 0) U) ((R.response k hk).child (R.childIndex 0) U)+
      receiverLoadedAction hk hsg (R.receiverCoordinateAction hk A)
        (R.receiverRestriction k U) (R.receiverRestriction k U) := by
  have hweight (i : Fin R.geometry.count) : (R.response k hk).weight i=1 := by
    change (R.geometry.child i).ratio^(2-2)=1
    simp
  have hsum : (∑ i : Fin R.geometry.count, (R.response k hk).weight i*
      A ((R.response k hk).child i U) ((R.response k hk).child i U))=
      ∑ i : Fin 2, A ((R.response k hk).child (R.childIndex i) U)
        ((R.response k hk).child (R.childIndex i) U) := by
    apply Fintype.sum_equiv R.childIndex.symm
    intro i
    rw [hweight,R.childIndex.apply_symm_apply,one_mul]
  rw [ResponseFrame.loaded_apply,R.bare_receiver_split,hsum]
  rw [Fin.sum_univ_two,receiverLoadedAction_apply,R.receiverRestriction_innerState]
  simp only [receiverCoordinateAction,pullAction_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  ring

theorem receiverRestriction_minimizes (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (R.geometry.Trace R.traceGeometry k))
    (x : R.geometry.Trace R.traceGeometry k) (U : R.geometry.Gauge R.traceGeometry k)
    (hU : minimizesFibre ((R.response k hk).loaded A) (R.response k hk).root x U) :
    minimizesFibre (receiverLoadedAction hk hsg (R.receiverCoordinateAction hk A))
      (receiverExteriorTrace k alpha p) (receiverExteriorTrace k alpha p (R.receiverRestriction k U))
      (R.receiverRestriction k U) := by
  refine ⟨rfl,?_⟩
  intro V hV
  have hroot : (R.response k hk).root (R.receiverReplacement hsg U V hV)=x :=
    (R.receiverReplacement_root hk hsg U V hV).trans hU.1
  have h := hU.2 (R.receiverReplacement hsg U V hV) hroot
  rw [R.loaded_receiver_split hk hsg,R.loaded_receiver_split hk hsg,
    R.receiverRetainedEnergy_replacement,R.receiverReplacement_central_child,
    R.receiverRestriction_replacement] at h
  linarith

/-- Actual global minimizing fields satisfy the produced complete
receiver normal equation; no new local-minimizer premise is imposed. -/
theorem receiverRestriction_eq_projection (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (R.geometry.Trace R.traceGeometry k))
    (hAs : actionSymmetric A) (hA : actionPSD A)
    (x : R.geometry.Trace R.traceGeometry k) (U : R.geometry.Gauge R.traceGeometry k)
    (hU : minimizesFibre ((R.response k hk).loaded A) (R.response k hk).root x U)
    (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k U)) :
    R.receiverRestriction k U=receiverFibreProjection hk hsg (R.receiverCoordinateAction hk A)
      (fun y => hA ((physicalCoordinates R hk).equiv.symm y)) V := by
  apply receiverFibreProjection_unique hk hsg (R.receiverCoordinateAction hk A)
    (fun y z => hAs ((physicalCoordinates R hk).equiv.symm y) ((physicalCoordinates R hk).equiv.symm z))
    (fun y => hA ((physicalCoordinates R hk).equiv.symm y)) V
  rw [hV]
  exact R.receiverRestriction_minimizes hk hsg A x U hU

theorem receiverRestriction_lift (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (R.geometry.Trace R.traceGeometry k))
    (hAs : actionSymmetric A) (hA : actionPSD A)
    (x : R.geometry.Trace R.traceGeometry k) (V : ReceiverFields k alpha p)
    (hV : receiverExteriorTrace k alpha p V=
      receiverExteriorTrace k alpha p (R.receiverRestriction k ((R.response k hk).lift A hA x))) :
    R.receiverRestriction k ((R.response k hk).lift A hA x)=
      receiverFibreProjection hk hsg (R.receiverCoordinateAction hk A)
        (fun y => hA ((physicalCoordinates R hk).equiv.symm y)) V :=
  R.receiverRestriction_eq_projection hk hsg A hAs hA x _
    ((R.response k hk).lift_minimizes A hAs hA x) V hV

end PhysicalModel
end RitzPk.Completion.Planar
