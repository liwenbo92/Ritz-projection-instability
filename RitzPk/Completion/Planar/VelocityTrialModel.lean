import RitzPk.Completion.Planar.StationaryEnergyCancellation
import RitzPk.Completion.Planar.VelocityTrialExtension

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def velocityTrialModelField (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) : R.geometry.Fields k :=
  ⟨fun i => (velocityTrialFrame hk strip R.positive hsg x v c).val (R.frameIndex.symm i),by
    intro i j z hi hj
    apply (velocityTrialFrame hk strip R.positive hsg x v c).property
    · rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
      exact hi
    · rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
      exact hj⟩

theorem velocityTrialModelField_root_value (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (i : R.geometry.Cell) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hi : edgePoint p e t ∈ R.geometry.cells i) :
    ((velocityTrialModelField R hk strip hsg x v c).val i).val (edgePoint p e t)=
      lineValue (physicalTrialEdgeTrace hk x e) t := by
  apply velocityTrialFrame_root hk strip R.positive he hsg x v c (R.frameIndex.symm i) e t ht
  rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
  exact hi

theorem velocityTrialModelField_anchor (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    ((velocityTrialModelField R hk strip hsg x v c).val
      (R.traceGeometry.rootCell R.traceGeometry.anchor)).val R.traceGeometry.anchor.val=0 := by
  have hi := R.traceGeometry.rootIncident R.traceGeometry.anchor
  rw [R.anchor_eq] at hi ⊢
  rw [velocityTrialModelField_root_value R hk strip he hsg x v c _ 0 alpha R.alpha_mem_unit hi]
  exact x.1.property

private def anchoredGauge (R : PhysicalModel alpha p) (U : R.geometry.Fields k)
    (h : (U.val (R.traceGeometry.rootCell R.traceGeometry.anchor)).val R.traceGeometry.anchor.val = 0) :
    R.geometry.Gauge R.traceGeometry k := ⟨U, h⟩

private theorem anchoredGauge_root (R : PhysicalModel alpha p) (hk : 0 < k) (U : R.geometry.Fields k)
    (h : (U.val (R.traceGeometry.rootCell R.traceGeometry.anchor)).val R.traceGeometry.anchor.val = 0)
    (y : R.geometry.Boundary) :
    ((R.response k hk).root (anchoredGauge R U h)).val y =
      (U.val (R.traceGeometry.rootCell y)).val y.val := rfl

private theorem anchoredGauge_child (R : PhysicalModel alpha p) (U : R.geometry.Fields k)
    (h : (U.val (R.traceGeometry.rootCell R.traceGeometry.anchor)).val R.traceGeometry.anchor.val = 0)
    (i : Fin R.geometry.count) (y : R.geometry.Boundary) :
    R.geometry.rawChild R.traceGeometry k i (anchoredGauge R U h) y =
      (U.val (R.traceGeometry.childCell i y)).val ((R.geometry.child i).apply y.val) := rfl

def velocityTrialModelGauge (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) : R.geometry.Gauge R.traceGeometry k :=
  anchoredGauge R (velocityTrialModelField R hk strip hsg x v c)
    (velocityTrialModelField_anchor R hk strip he hsg x v c)

theorem velocityTrialModelGauge_root (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    (R.response k hk).root (velocityTrialModelGauge R hk strip he hsg x v c)=
      (physicalCoordinates R hk).equiv.symm x := by
  apply Subtype.ext
  funext y
  obtain ⟨e,t,ht,hy⟩ := R.edge_cover y
  have hi := R.traceGeometry.rootIncident y
  rw [← hy] at hi
  have hvalue := velocityTrialModelField_root_value R hk strip he hsg x v c
    (R.traceGeometry.rootCell y) e t ht hi
  have hcoord := (physicalCoordinates R hk).wholeEdge x e t ht
  have hy' : (⟨edgePoint p e t,R.edge_mem e t ht⟩ : R.geometry.Boundary)=y := Subtype.ext hy
  rw [hy'] at hcoord
  unfold velocityTrialModelGauge
  rw [anchoredGauge_root,← hy,hvalue]
  exact hcoord.symm

theorem velocityTrialModelGauge_raw_central (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (y : R.geometry.Boundary) :
    R.geometry.rawChild R.traceGeometry k (R.childIndex 0)
        (velocityTrialModelGauge R hk strip he hsg x v c) y=
      ((physicalCoordinates R hk).equiv.symm (x+p.epsilon • v)).val y+p.epsilon*c := by
  obtain ⟨e,t,ht,hy⟩ := R.edge_cover y
  have hpoint : (R.geometry.child (R.childIndex 0)).apply y.val=
      centralEdgePoint alpha p e t := by rw [← hy,trialModel_central_edge]
  have hi := R.traceGeometry.childIncident (R.childIndex 0) y
  rw [hpoint] at hi
  have hi' : centralEdgePoint alpha p e t ∈ frameTriangle alpha p
      (R.frameIndex.symm (R.traceGeometry.childCell (R.childIndex 0) y)) := by
    rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
    exact hi
  have hvalue := velocityTrialFrame_central hk strip R.positive he hsg x v c _ e t ht hi'
  have hcoord := (physicalCoordinates R hk).wholeEdge (x+p.epsilon • v) e t ht
  have hy' : (⟨edgePoint p e t,R.edge_mem e t ht⟩ : R.geometry.Boundary)=y := Subtype.ext hy
  rw [hy'] at hcoord
  unfold velocityTrialModelGauge
  rw [anchoredGauge_child]
  simp only [velocityTrialModelField]
  rw [hpoint,hvalue]
  exact congrArg (fun a : ℝ => a+p.epsilon*c) hcoord.symm

theorem velocityTrialModelGauge_raw_receiver (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (y : R.geometry.Boundary) :
    R.geometry.rawChild R.traceGeometry k (R.childIndex 1)
        (velocityTrialModelGauge R hk strip he hsg x v c) y=lineValue x.1.val 1 := by
  obtain ⟨e,t,ht,hy⟩ := R.edge_cover y
  have hpoint : (R.geometry.child (R.childIndex 1)).apply y.val=
      trialReceiverChildPoint alpha p e t := by rw [← hy,trialModel_receiver_edge]
  have hi := R.traceGeometry.childIncident (R.childIndex 1) y
  rw [hpoint] at hi
  have hi' : trialReceiverChildPoint alpha p e t ∈ frameTriangle alpha p
      (R.frameIndex.symm (R.traceGeometry.childCell (R.childIndex 1) y)) := by
    rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
    exact hi
  unfold velocityTrialModelGauge
  rw [anchoredGauge_child]
  simp only [velocityTrialModelField]
  rw [hpoint]
  exact velocityTrialFrame_receiver_cap hk strip R.positive hsg x v c _
    (traceEdgeCapOwner e) _ hi' (trialReceiverChildPoint_mem_cap hsg e t ht)

theorem velocityTrialModelGauge_central_child (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    (R.response k hk).child (R.childIndex 0) (velocityTrialModelGauge R hk strip he hsg x v c)=
      (physicalCoordinates R hk).equiv.symm (x+p.epsilon • v) := by
  apply Subtype.ext
  funext y
  change R.geometry.rawChild R.traceGeometry k (R.childIndex 0)
      (velocityTrialModelGauge R hk strip he hsg x v c) y-
    R.geometry.rawChild R.traceGeometry k (R.childIndex 0)
      (velocityTrialModelGauge R hk strip he hsg x v c) R.traceGeometry.anchor=_
  rw [velocityTrialModelGauge_raw_central,velocityTrialModelGauge_raw_central,R.trace_value_anchor_zero]
  ring

theorem velocityTrialModelGauge_receiver_child (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    (R.response k hk).child (R.childIndex 1) (velocityTrialModelGauge R hk strip he hsg x v c)=0 := by
  apply Subtype.ext
  funext y
  change R.geometry.rawChild R.traceGeometry k (R.childIndex 1)
      (velocityTrialModelGauge R hk strip he hsg x v c) y-
    R.geometry.rawChild R.traceGeometry k (R.childIndex 1)
      (velocityTrialModelGauge R hk strip he hsg x v c) R.traceGeometry.anchor=0
  rw [velocityTrialModelGauge_raw_receiver,velocityTrialModelGauge_raw_receiver,sub_self]

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- Arbitrary full normalized root and velocity; c is the one common
raw child velocity constant, preserved until the trace quotient. -/
def normalizedVelocityTrial (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) : R.geometry.Gauge R.traceGeometry k :=
  velocityTrialModelGauge R hk strip he hsg (shortScaleInv p.u x) (shortScaleInv p.u v) c

theorem normalizedVelocityTrial_root (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    (R.response k hk).root (R.normalizedVelocityTrial hk strip he hsg x v c)=R.normalizedRoot hk x :=
  velocityTrialModelGauge_root R hk strip he hsg (shortScaleInv p.u x) (shortScaleInv p.u v) c

theorem normalizedVelocityTrial_central_child (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    (R.response k hk).child (R.childIndex 0) (R.normalizedVelocityTrial hk strip he hsg x v c)=
      R.normalizedRoot hk (x+p.epsilon • v) := by
  unfold normalizedVelocityTrial
  rw [velocityTrialModelGauge_central_child]
  change (physicalCoordinates R hk).equiv.symm (shortScaleInv p.u x+p.epsilon • shortScaleInv p.u v)=
    (physicalCoordinates R hk).equiv.symm (shortScaleInv p.u (x+p.epsilon • v))
  rw [(shortScaleInv p.u).map_add,(shortScaleInv p.u).map_smul]

theorem normalizedVelocityTrial_receiver_child (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    (R.response k hk).child (R.childIndex 1) (R.normalizedVelocityTrial hk strip he hsg x v c)=0 :=
  velocityTrialModelGauge_receiver_child R hk strip he hsg
    (shortScaleInv p.u x) (shortScaleInv p.u v) c

/-- Exact arbitrary velocity, at finite parameters, in every state block. -/
theorem normalizedVelocityTrial_velocity (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    R.normalizedCentralVelocity hk x (R.normalizedVelocityTrial hk strip he hsg x v c)=v := by
  unfold normalizedCentralVelocity
  rw [R.normalizedVelocityTrial_central_child hk strip he hsg x v c]
  change p.epsilon⁻¹ • (R.normalizedTrace hk (R.normalizedRoot hk (x+p.epsilon • v))-x)=v
  rw [R.normalizedTrace_normalizedRoot,show x+p.epsilon • v-x=p.epsilon • v by abel,smul_smul,
    inv_mul_cancel₀ R.positive.epsilon_pos.ne',one_smul]

/-- Exact full-field residual. In dimension two both child weights are
one, and the receiver load vanishes by its actual constant trace. -/
theorem normalizedVelocityTrial_residual (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    let U := R.normalizedVelocityTrial hk strip he hsg x v c
    R.finiteResidual hk x U=(p.u/p.epsilon)*(R.response k hk).bare U U+
      2*R.normalizedCap hk x v+p.epsilon*R.normalizedCap hk v v := by
  dsimp only
  let U := R.normalizedVelocityTrial hk strip he hsg x v c
  unfold finiteResidual
  rw [R.loaded_two_child_split hk,R.normalizedVelocityTrial_central_child,
    R.normalizedVelocityTrial_receiver_child]
  simp only [map_zero,LinearMap.zero_apply,add_zero]
  calc
    _ = (p.u*(R.response k hk).bare U U+
        (R.normalizedCap hk (x+p.epsilon • v) (x+p.epsilon • v)-R.normalizedCap hk x x))/p.epsilon := by
      rw [R.normalizedCap_apply,R.normalizedCap_apply]
      field_simp [R.positive.epsilon_pos.ne'] <;> ring
    _ = _ := by
      rw [action_expand _ (R.normalizedCap_symmetric hk)]
      field_simp [R.positive.epsilon_pos.ne'] <;> ring

end PhysicalModel
end RitzPk.Completion.Planar
