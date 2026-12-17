import RitzPk.Completion.Planar.FullTrial

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzMain.Geometry.OrderedRefinement
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def fullTrialModelField (R : PhysicalModel alpha p) (hk : 0 < k) (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) : R.geometry.Fields k :=
  ⟨fun i => (fullTrialField hk strip R.positive he hsg x).val (R.frameIndex.symm i),by
    intro i j z hi hj
    apply (fullTrialField hk strip R.positive he hsg x).property
    · rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
      exact hi
    · rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
      exact hj⟩

@[simp] theorem fullTrialModelField_cell (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 18) :
    (fullTrialModelField R hk strip he hsg x).val (R.frameIndex i)=
      (fullTrialField hk strip R.positive he hsg x).val i := by
  simp only [fullTrialModelField,R.frameIndex.symm_apply_apply]

theorem fullTrialModelField_root_value (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : R.geometry.Cell) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hi : edgePoint p e t ∈ R.geometry.cells i) :
    ((fullTrialModelField R hk strip he hsg x).val i).val (edgePoint p e t)=
      lineValue (physicalTrialEdgeTrace hk x e) t := by
  apply fullTrialField_root hk strip R.positive he hsg x (R.frameIndex.symm i) e t ht
  rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
  exact hi

theorem fullTrialModelField_anchor (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    ((fullTrialModelField R hk strip he hsg x).val
      (R.traceGeometry.rootCell R.traceGeometry.anchor)).val R.traceGeometry.anchor.val=0 := by
  have hi := R.traceGeometry.rootIncident R.traceGeometry.anchor
  rw [R.anchor_eq] at hi ⊢
  rw [fullTrialModelField_root_value R hk strip he hsg x _ 0 alpha R.alpha_mem_unit hi]
  exact x.1.property

/-- Gauging changes no coefficient: the constructed root anchor is
already zero. In particular both raw child constants are retained. -/
def fullTrialModelGauge (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) : R.geometry.Gauge R.traceGeometry k :=
  ⟨fullTrialModelField R hk strip he hsg x,fullTrialModelField_anchor R hk strip he hsg x⟩

theorem fullTrialModelGauge_root (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    R.geometry.root R.traceGeometry k (fullTrialModelGauge R hk strip he hsg x)=
      (physicalCoordinates R hk).equiv.symm x := by
  apply Subtype.ext
  funext y
  obtain ⟨e,t,ht,hy⟩ := R.edge_cover y
  have hi := R.traceGeometry.rootIncident y
  rw [← hy] at hi
  have hvalue := fullTrialModelField_root_value R hk strip he hsg x
    (R.traceGeometry.rootCell y) e t ht hi
  have hcoord := (physicalCoordinates R hk).wholeEdge x e t ht
  have hy' : (⟨edgePoint p e t,R.edge_mem e t ht⟩ : R.geometry.Boundary)=y := Subtype.ext hy
  rw [hy'] at hcoord
  change ((fullTrialModelField R hk strip he hsg x).val (R.traceGeometry.rootCell y)).val y.val=_
  rw [← hy,hvalue]
  exact hcoord.symm

theorem fullTrialModelGauge_raw_central (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (y : R.geometry.Boundary) :
    R.geometry.rawChild R.traceGeometry k (R.childIndex 0)
        (fullTrialModelGauge R hk strip he hsg x) y=
      ((physicalCoordinates R hk).equiv.symm (physicalTrialCentralState hk p.eta p.epsilon x)).val y+
        p.epsilon*physicalTrialCommonVelocity alpha p.eta x.1.val := by
  obtain ⟨e,t,ht,hy⟩ := R.edge_cover y
  have hpoint : (R.geometry.child (R.childIndex 0)).apply y.val=
      centralEdgePoint alpha p e t := by rw [← hy,trialModel_central_edge]
  have hi := R.traceGeometry.childIncident (R.childIndex 0) y
  rw [hpoint] at hi
  have hi' : centralEdgePoint alpha p e t ∈ frameTriangle alpha p
      (R.frameIndex.symm (R.traceGeometry.childCell (R.childIndex 0) y)) := by
    rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
    exact hi
  have hvalue := fullTrialField_central hk strip R.positive he hsg x _ e t ht hi'
  have hcoord := (physicalCoordinates R hk).wholeEdge
    (physicalTrialCentralState hk p.eta p.epsilon x) e t ht
  have hy' : (⟨edgePoint p e t,R.edge_mem e t ht⟩ : R.geometry.Boundary)=y := Subtype.ext hy
  rw [hy'] at hcoord
  change ((fullTrialField hk strip R.positive he hsg x).val
    (R.frameIndex.symm (R.traceGeometry.childCell (R.childIndex 0) y))).val
      ((R.geometry.child (R.childIndex 0)).apply y.val)=_
  rw [hpoint,hvalue]
  exact congrArg (fun a : ℝ => a+p.epsilon*physicalTrialCommonVelocity alpha p.eta x.1.val) hcoord.symm

theorem fullTrialModelGauge_raw_receiver (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (y : R.geometry.Boundary) :
    R.geometry.rawChild R.traceGeometry k (R.childIndex 1)
        (fullTrialModelGauge R hk strip he hsg x) y=receiverTrialCommonValue x := by
  obtain ⟨e,t,ht,hy⟩ := R.edge_cover y
  have hpoint : (R.geometry.child (R.childIndex 1)).apply y.val=
      trialReceiverChildPoint alpha p e t := by rw [← hy,trialModel_receiver_edge]
  have hi := R.traceGeometry.childIncident (R.childIndex 1) y
  rw [hpoint] at hi
  have hi' : trialReceiverChildPoint alpha p e t ∈ frameTriangle alpha p
      (R.frameIndex.symm (R.traceGeometry.childCell (R.childIndex 1) y)) := by
    rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
    exact hi
  change ((fullTrialField hk strip R.positive he hsg x).val
    (R.frameIndex.symm (R.traceGeometry.childCell (R.childIndex 1) y))).val
      ((R.geometry.child (R.childIndex 1)).apply y.val)=_
  rw [hpoint]
  exact fullTrialField_constant_on_receiver_cap hk strip R.positive he hsg x _
    (traceEdgeCapOwner e) _ hi' (trialReceiverChildPoint_mem_cap hsg e t ht)

/-- Exact full central child map in the existing physical response. -/
theorem fullTrialModelGauge_central_child (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    (R.response k hk).child (R.childIndex 0) (fullTrialModelGauge R hk strip he hsg x)=
      (physicalCoordinates R hk).equiv.symm (physicalTrialCentralState hk p.eta p.epsilon x) := by
  apply Subtype.ext
  funext y
  change R.geometry.rawChild R.traceGeometry k (R.childIndex 0)
      (fullTrialModelGauge R hk strip he hsg x) y-
    R.geometry.rawChild R.traceGeometry k (R.childIndex 0)
      (fullTrialModelGauge R hk strip he hsg x) R.traceGeometry.anchor=_
  rw [fullTrialModelGauge_raw_central,fullTrialModelGauge_raw_central,R.trace_value_anchor_zero]
  ring

/-- Exact zero of the full receiver child trace quotient. The physical
constant F(1) is removed only at this final quotient operation. -/
theorem fullTrialModelGauge_receiver_child (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    (R.response k hk).child (R.childIndex 1) (fullTrialModelGauge R hk strip he hsg x)=0 := by
  apply Subtype.ext
  funext y
  change R.geometry.rawChild R.traceGeometry k (R.childIndex 1)
      (fullTrialModelGauge R hk strip he hsg x) y-
    R.geometry.rawChild R.traceGeometry k (R.childIndex 1)
      (fullTrialModelGauge R hk strip he hsg x) R.traceGeometry.anchor=0
  rw [fullTrialModelGauge_raw_receiver,fullTrialModelGauge_raw_receiver,sub_self]

end RitzPk.Completion.Planar
