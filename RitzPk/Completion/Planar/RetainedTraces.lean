import RitzPk.Completion.Planar.RetainedExpansion

/-!
# Whole root and raw central traces of arbitrary retained fields

The ten-cell pullback is tied to the original physical quotient maps.
The complete raw central polynomial restores the same common physical
constant on every edge before the velocity is formed. In particular its
F component gives the original characteristic mismatch exactly.

All trace identities hold along whole edges, with the original reversed
U material orientation. They are not endpoint interpolation assertions.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem literalEdgeParameter_involutive (e : Fin 4) (t : ℝ) :
    literalEdgeParameter e (literalEdgeParameter e t)=t := by
  unfold literalEdgeParameter
  split_ifs <;> ring

theorem retainedRootOwner_edge (e : Fin 4) : retainedCollarEdgeIndex (trialRootOwner e)=e := by
  fin_cases e <;> rfl

theorem retainedRootOwner_cell (e : Fin 4) : retainedCollarCellIndex (trialRootOwner e)=0 := by
  fin_cases e <;> rfl

theorem retainedCentralOwner_edge (e : Fin 4) : retainedCollarEdgeIndex (trialCentralOwner e)=e := by
  fin_cases e <;> rfl

theorem retainedCentralOwner_cell (e : Fin 4) : retainedCollarCellIndex (trialCentralOwner e)=1 := by
  fin_cases e <;> rfl

theorem retainedMaterialMap_root (e : Fin 4) (t : ℝ) :
    retainedMaterialMap alpha p (trialRootOwner e)
      (stripPoint (literalEdgeParameter e t) 0)=edgePoint p e t := by
  simp only [retainedMaterialMap,retainedRootOwner_edge,retainedRootOwner_cell]
  exact literalCollar_root_point alpha p e t

theorem retainedMaterialMap_central (e : Fin 4) (t : ℝ) :
    retainedMaterialMap alpha p (trialCentralOwner e)
      (stripPoint (literalEdgeParameter e t) 1)=centralEdgePoint alpha p e t := by
  simp only [retainedMaterialMap,retainedCentralOwner_edge,retainedCentralOwner_cell]
  exact literalCollar_child_point alpha p e t

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def retainedRootTrace (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) :
    totalDegreeSpace 1 k :=
  literalCollarTrace hk ((physicalCoordinates R hk).equiv ((R.response k hk).root U)) e

def retainedRawCentralTrace (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) :
    totalDegreeSpace 1 k :=
  literalCollarPolynomial e
    (physicalTrialEdgeTrace hk
      ((physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 0) U)) e+
      lineConstant k (R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U R.traceGeometry.anchor))

def retainedRawCentralVelocity (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) :
    totalDegreeSpace 1 k :=
  p.epsilon⁻¹ • (R.retainedRawCentralTrace hk U e-R.retainedRootTrace hk U e)

theorem retainedMaterialRestriction_root_parameter
    (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ((R.retainedMaterialRestriction k U).val (trialRootOwner e)).val
        (stripPoint (literalEdgeParameter e t) 0)=
      lineValue (R.retainedRootTrace hk U e) (literalEdgeParameter e t) := by
  rw [R.retainedMaterialRestriction_value,retainedMaterialMap_root]
  have hc := (physicalCoordinates R hk).wholeEdge
    ((physicalCoordinates R hk).equiv ((R.response k hk).root U)) e t ht
  rw [LinearEquiv.symm_apply_apply] at hc
  have hi : edgePoint p e t ∈ R.geometry.cells
      (R.frameIndex (retainedFrameIndex (trialRootOwner e))) := by
    rw [R.frameCells_eq]
    exact trialRootOwner_mem alpha p e t ht
  have hm := U.val.property (R.frameIndex (retainedFrameIndex (trialRootOwner e)))
    (R.traceGeometry.rootCell ⟨edgePoint p e t,R.edge_mem e t ht⟩) _ hi
      (R.traceGeometry.rootIncident ⟨edgePoint p e t,R.edge_mem e t ht⟩)
  change _=lineValue (literalCollarPolynomial e (physicalTrialEdgeTrace hk
    ((physicalCoordinates R hk).equiv ((R.response k hk).root U)) e)) (literalEdgeParameter e t)
  rw [literalCollarPolynomial_value]
  exact hm.trans hc

theorem retainedMaterialRestriction_root
    (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ((R.retainedMaterialRestriction k U).val (trialRootOwner e)).val (stripPoint t 0)=
      lineValue (R.retainedRootTrace hk U e) t := by
  have h := R.retainedMaterialRestriction_root_parameter hk U e
    (literalEdgeParameter e t) (literalEdgeParameter_mem e t ht)
  simpa only [literalEdgeParameter_involutive] using h

theorem retainedMaterialRestriction_central_parameter
    (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ((R.retainedMaterialRestriction k U).val (trialCentralOwner e)).val
        (stripPoint (literalEdgeParameter e t) 1)=
      lineValue (R.retainedRawCentralTrace hk U e) (literalEdgeParameter e t) := by
  rw [R.retainedMaterialRestriction_value,retainedMaterialMap_central]
  let y : R.geometry.Boundary := ⟨edgePoint p e t,R.edge_mem e t ht⟩
  have hpoint : (R.geometry.child (R.childIndex 0)).apply y.val=
      centralEdgePoint alpha p e t := trialModel_central_edge R e t
  have hi : centralEdgePoint alpha p e t ∈ R.geometry.cells
      (R.frameIndex (retainedFrameIndex (trialCentralOwner e))) := by
    rw [R.frameCells_eq]
    exact trialCentralOwner_mem alpha p e t ht
  have hj := R.traceGeometry.childIncident (R.childIndex 0) y
  rw [hpoint] at hj
  have hm := U.val.property (R.frameIndex (retainedFrameIndex (trialCentralOwner e)))
    (R.traceGeometry.childCell (R.childIndex 0) y) _ hi hj
  have hc := (physicalCoordinates R hk).wholeEdge
    ((physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 0) U)) e t ht
  rw [LinearEquiv.symm_apply_apply] at hc
  change R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U y-
    R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U R.traceGeometry.anchor=
      lineValue (physicalTrialEdgeTrace hk
        ((physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 0) U)) e) t at hc
  have hraw : (U.val.val (R.frameIndex (retainedFrameIndex (trialCentralOwner e)))).val
      (centralEdgePoint alpha p e t)=R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U y := by
    change _=(U.val.val (R.traceGeometry.childCell (R.childIndex 0) y)).val
      ((R.geometry.child (R.childIndex 0)).apply y.val)
    rw [hpoint]
    exact hm
  change _=lineValue (literalCollarPolynomial e _) (literalEdgeParameter e t)
  rw [literalCollarPolynomial_value,hraw]
  change _=lineValue (physicalTrialEdgeTrace hk
    ((physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 0) U)) e) t+
      R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U R.traceGeometry.anchor
  linarith

theorem retainedMaterialRestriction_central
    (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ((R.retainedMaterialRestriction k U).val (trialCentralOwner e)).val (stripPoint t 1)=
      lineValue (R.retainedRawCentralTrace hk U e) t := by
  have h := R.retainedMaterialRestriction_central_parameter hk U e
    (literalEdgeParameter e t) (literalEdgeParameter_mem e t ht)
  simpa only [literalEdgeParameter_involutive] using h

/-- The actual subtracted bottom trace is zero on the whole root edge. -/
theorem retainedDeviation_bottom (U : R.geometry.Gauge R.traceGeometry k)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (R.retainedDeviation (R.retainedRootTrace hk U) U (trialRootOwner e)).val
      (stripPoint t 0)=0 := by
  change p.epsilon⁻¹ * (((R.retainedMaterialRestriction k U).val (trialRootOwner e)).val
    (stripPoint t 0)-(retainedMaterialBase (R.retainedRootTrace hk U) (trialRootOwner e)).val
      (stripPoint t 0))=0
  rw [R.retainedMaterialRestriction_root hk U e t ht]
  simp only [retainedMaterialBase,retainedRootOwner_edge,materialStripBase_value,sub_self,mul_zero]

/-- The full raw velocity, including its common constant, is the exact
top trace of the deviation; no first-order approximation is used. -/
theorem retainedDeviation_top (U : R.geometry.Gauge R.traceGeometry k)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (R.retainedDeviation (R.retainedRootTrace hk U) U (trialCentralOwner e)).val
      (stripPoint t 1)=lineValue (R.retainedRawCentralVelocity hk U e) t := by
  change p.epsilon⁻¹ * (((R.retainedMaterialRestriction k U).val (trialCentralOwner e)).val
    (stripPoint t 1)-(retainedMaterialBase (R.retainedRootTrace hk U) (trialCentralOwner e)).val
      (stripPoint t 1))=_
  rw [R.retainedMaterialRestriction_central hk U e t ht]
  simp only [retainedMaterialBase,retainedCentralOwner_edge,materialStripBase_value]
  rfl

@[simp] theorem retainedRawCentralTrace_F (U : R.geometry.Gauge R.traceGeometry k) :
    R.retainedRawCentralTrace hk U 0=R.rawCentralF hk U := rfl

/-- Exact identification with the inherited mismatch, before any norm
bound or eta choice. Its common physical component has not been removed. -/
theorem characteristicMismatch_retainedVelocity (U : R.geometry.Gauge R.traceGeometry k) :
    R.characteristicMismatch hk U=R.retainedRawCentralVelocity hk U 0-
      characteristicVelocity hk alpha (R.retainedRootTrace hk U 0) := rfl

end PhysicalModel
end RitzPk.Completion.Planar
