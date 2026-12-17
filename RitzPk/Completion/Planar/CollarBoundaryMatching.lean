import RitzPk.Completion.Planar.CollarLiteralGeometry

/-!
# Whole physical root, child and radial traces of the literal collars

Every statement concerns complete polynomials on complete edges. The
original state orientation is restored on U by the full reversal. The
ordinary shared radial edges agree pointwise for every radial parameter;
no nodal sample is used as a replacement for full trace matching.

This is a boundary-compatibility layer. It does not infer whole-frame
admissibility from these edge formulas, and does not supply the receiver.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def literalEdgeParameter (e : Fin 4) (t : ℝ) : ℝ := if e=1 then 1-t else t

theorem literalEdgeParameter_mem (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    literalEdgeParameter e t ∈ Icc (0:ℝ) 1 := by
  unfold literalEdgeParameter
  split_ifs
  · constructor <;> linarith [ht.1,ht.2]
  · exact ht

theorem literalCollarPolynomial_value (e : Fin 4) (q : totalDegreeSpace 1 k) (t : ℝ) :
    lineValue (literalCollarPolynomial e q) (literalEdgeParameter e t)=lineValue q t := by
  unfold literalCollarPolynomial literalEdgeParameter
  split_ifs
  · rw [lineReverse_value,show 1-(1-t)=t by ring]
  · rfl

def centralEdgePoint (alpha : ℝ) (p : Parameters) (e : Fin 4) (t : ℝ) : E 2 :=
  (1-t) • ofPoint (RitzPk.PlanarGeometry.centralChild alpha p.u p.eta p.epsilon
    (edgeVertices e 0))+
    t • ofPoint (RitzPk.PlanarGeometry.centralChild alpha p.u p.eta p.epsilon
      (edgeVertices e 1))

def literalRadialPoint (alpha : ℝ) (p : Parameters) (v : Fin 4) (r : ℝ) : E 2 :=
  ofPoint (RitzPk.PlanarGeometry.parent p.u v)+(p.epsilon*r) •
    (ofPoint (RitzPk.PlanarGeometry.center alpha p.u p.eta)-
      ofPoint (RitzPk.PlanarGeometry.parent p.u v))

theorem literalCollar_root_point (alpha : ℝ) (p : Parameters) (e : Fin 4) (t : ℝ) :
    collarCellMap (literalCollarStart p e) (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) p.epsilon 0
      (stripPoint (literalEdgeParameter e t) 0)=edgePoint p e t := by
  rw [collarCellMap_bottom]
  fin_cases e <;> ext a <;> fin_cases a <;>
    simp [literalCollarStart,literalCollarEdge,literalEdgeParameter,literalCollarVertices,
      edgePoint,edgeVertices,ofPoint,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring

theorem literalCollar_child_point (alpha : ℝ) (p : Parameters) (e : Fin 4) (t : ℝ) :
    collarCellMap (literalCollarStart p e) (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) p.epsilon 1
      (stripPoint (literalEdgeParameter e t) 1)=centralEdgePoint alpha p e t := by
  rw [collarCellMap_top]
  fin_cases e <;> ext a <;> fin_cases a <;>
    simp [literalCollarStart,literalCollarEdge,literalCollarDisplacement,literalEdgeParameter,
      literalCollarVertices,centralEdgePoint,edgeVertices,ofPoint,RitzPk.PlanarGeometry.centralChild,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring

theorem literalCollar_left_point (alpha : ℝ) (p : Parameters) (e : Fin 4) (r : ℝ) :
    collarCellMap (literalCollarStart p e) (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) p.epsilon 0 (stripPoint 0 r)=
      literalRadialPoint alpha p (literalCollarVertices e 0) r := by
  rw [collarCellMap_left]
  rfl

theorem literalCollar_right_point (alpha : ℝ) (p : Parameters) (e : Fin 4) (r : ℝ) :
    collarCellMap (literalCollarStart p e) (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) p.epsilon 1 (stripPoint 1 r)=
      literalRadialPoint alpha p (literalCollarVertices e 1) r := by
  rw [collarCellMap_right]
  unfold literalRadialPoint literalCollarEdge literalCollarDisplacement literalCollarStart
  module

theorem literalPhysicalCollarTrial_root (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((literalPhysicalCollarTrial hk strip hp x e).val 0).val (edgePoint p e t)=
      lineValue (physicalTrialEdgeTrace hk x e) t := by
  rw [← literalCollar_root_point alpha p e t]
  unfold literalPhysicalCollarTrial finitePhysicalCollarTrial
  rw [physicalCollarTransport_at_map,
    finiteMaterialStripTrial_bottom hk strip _ _ _ _ _ (literalEdgeParameter_mem e t ht)]
  exact literalCollarPolynomial_value e _ t

theorem literalPhysicalCollarTrial_child (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((literalPhysicalCollarTrial hk strip hp x e).val 1).val (centralEdgePoint alpha p e t)=
      lineValue (physicalTrialEdgeTrace hk x e+p.epsilon •
        physicalTrialRawEdgeVelocity hk p.eta x e) t := by
  rw [← literalCollar_child_point alpha p e t]
  unfold literalPhysicalCollarTrial finitePhysicalCollarTrial
  rw [physicalCollarTransport_at_map,
    finiteMaterialStripTrial_top hk strip _ _ _ _ _ (literalEdgeParameter_mem e t ht)]
  change lineValue (literalCollarPolynomial e (physicalTrialEdgeTrace hk x e))
      (literalEdgeParameter e t)+
    p.epsilon*lineValue (literalCollarPolynomial e (physicalTrialRawEdgeVelocity hk p.eta x e))
      (literalEdgeParameter e t)=_
  rw [literalCollarPolynomial_value,literalCollarPolynomial_value]
  rfl

theorem literalPhysicalCollarTrial_left (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((literalPhysicalCollarTrial hk strip hp x e).val 0).val
      (literalRadialPoint alpha p (literalCollarVertices e 0) r)=
      lineValue (literalCollarTrace hk x e) 0+
        p.epsilon*r*lineValue (literalCollarVelocity hk p.eta x e) 0 := by
  rw [← literalCollar_left_point alpha p e r]
  unfold literalPhysicalCollarTrial finitePhysicalCollarTrial
  rw [physicalCollarTransport_at_map]
  change ((materialStripBase (literalCollarTrace hk x e)).val 0).val (stripPoint 0 r)+
    p.epsilon*((materialStripDeviation hk strip _ (literalCollarTrace hk x e)
      (literalCollarVelocity hk p.eta x e)).val 0).val (stripPoint 0 r)=_
  rw [materialStripBase_value,materialStripDeviation_left hk strip _ _ _ r hr]
  ring

theorem literalPhysicalCollarTrial_right (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((literalPhysicalCollarTrial hk strip hp x e).val 1).val
      (literalRadialPoint alpha p (literalCollarVertices e 1) r)=
      lineValue (literalCollarTrace hk x e) 1+
        p.epsilon*r*lineValue (literalCollarVelocity hk p.eta x e) 1 := by
  rw [← literalCollar_right_point alpha p e r]
  unfold literalPhysicalCollarTrial finitePhysicalCollarTrial
  rw [physicalCollarTransport_at_map]
  change ((materialStripBase (literalCollarTrace hk x e)).val 1).val (stripPoint 1 r)+
    p.epsilon*((materialStripDeviation hk strip _ (literalCollarTrace hk x e)
      (literalCollarVelocity hk p.eta x e)).val 1).val (stripPoint 1 r)=_
  rw [materialStripBase_value,materialStripDeviation_right hk strip _ _ _ r hr]
  ring

/-- Four complete radial interfaces, in the order v,p,a,r. The first is
subsequently cut away for the receiver; no retained-cell interface is altered. -/
theorem literalPhysicalCollarTrial_radial_matches (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((literalPhysicalCollarTrial hk strip hp x 0).val 1).val (literalRadialPoint alpha p 2 r)=
      ((literalPhysicalCollarTrial hk strip hp x 3).val 0).val (literalRadialPoint alpha p 2 r) ∧
    ((literalPhysicalCollarTrial hk strip hp x 3).val 1).val (literalRadialPoint alpha p 3 r)=
      ((literalPhysicalCollarTrial hk strip hp x 2).val 0).val (literalRadialPoint alpha p 3 r) ∧
    ((literalPhysicalCollarTrial hk strip hp x 2).val 1).val (literalRadialPoint alpha p 0 r)=
      ((literalPhysicalCollarTrial hk strip hp x 1).val 0).val (literalRadialPoint alpha p 0 r) ∧
    ((literalPhysicalCollarTrial hk strip hp x 1).val 1).val (literalRadialPoint alpha p 1 r)=
      ((literalPhysicalCollarTrial hk strip hp x 0).val 0).val (literalRadialPoint alpha p 1 r) := by
  have hl (e : Fin 4) := literalPhysicalCollarTrial_left hk strip hp x e r hr
  have hr' (e : Fin 4) := literalPhysicalCollarTrial_right hk strip hp x e r hr
  let hbase := planarTraceOfState hk x
  have hvals := physicalTrial_raw_vertex_matches hk p.eta x
  have hF := hr' 0
  have hBl := hl 3
  have hBr := hr' 3
  have hVl := hl 2
  have hVr := hr' 2
  have hUl := hl 1
  have hUr := hr' 1
  have hFl := hl 0
  simp [literalCollarVertices,literalCollarTrace,literalCollarVelocity,
    literalCollarPolynomial,lineReverse_value,sub_zero,sub_self] at hF hBl hBr hVl hVr hUl hUr hFl
  constructor
  · rw [hF,hBl]
    change lineValue hbase.F 1+_=lineValue hbase.B 0+_
    rw [hbase.v_match,hvals.2.2.1]
  constructor
  · rw [hBr,hVl]
    change lineValue hbase.B 1+_=lineValue hbase.V 0+_
    rw [hbase.p_match,hvals.2.2.2]
  constructor
  · rw [hVr,hUl]
    change lineValue hbase.V 1+_=lineValue hbase.U 1+_
    rw [hbase.a_match,hvals.2.1]
  · rw [hUr,hFl]
    change lineValue hbase.U 0+_=lineValue hbase.F 0+_
    rw [hbase.r_match,hvals.1]

end RitzPk.Completion.Planar
