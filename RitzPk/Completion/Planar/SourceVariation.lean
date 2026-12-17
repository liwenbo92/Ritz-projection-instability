import RitzPk.Completion.Planar.VelocityTrialModel
import RitzPk.Completion.Planar.PhysicalMinimizerMaps
import RitzPk.Completion.Planar.MixedCenter

/-!
# The actual complete physical source variation

The original three source definitions are relocated verbatim from Rows.
The constructed variation is a complete matched eighteen-cell field.
Its quotient velocity is K1-K1(alpha), but its raw common velocity is
K1(alpha). All four raw central edges are therefore the original
(K1,0,0,Dk(1-t)), not a quotient-only substitute.

The complete stationary normal equation gives an exact finite source
row with the actual central child cap. Its difference from the root-cap
row is epsilon times the full central-velocity pairing. This does not
identify the separate source-cut/receiver transfer decomposition or
claim that its divided remainders have already been paid.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def sourceState (C : EndpointCalibration k) (alpha : ℝ) : PlanarState k alpha :=
  (characteristicSource C alpha,0,0,0)

/-- The raw common component K1(alpha) remains in the source calculation. -/
def sourceVelocity (C : EndpointCalibration k) (hk : 0 < k) : Fin 4 → totalDegreeSpace 1 k :=
  ![C.Kone,0,0,lineEndpointAffine hk (endpointDimension k) 0]

def physicalSourceScalar (alpha eta : ℝ) (w B : totalDegreeSpace 1 k) : ℝ :=
  lineValue w 1-(1-alpha)*eta*lineValue (lineDerivative B) 0

theorem EndpointCalibration.Kone_unique (hk : 0 < k) (C D : EndpointCalibration k) :
    C.Kone=D.Kone := by
  apply sub_eq_zero.mp
  apply (stripPair_eq_zero_iff hk _).mp
  rw [← stripAction_apply,map_sub,stripAction_apply,stripAction_apply,C.right,D.right,sub_self]

theorem EndpointCalibration.Kone_zero (hk : 0 < k) (C : EndpointCalibration k) :
    lineValue C.Kone 0=0 := by
  rw [C.Kone_unique hk (recoveredEndpointCalibration k hk)]
  change (RitzPk.Strip.endpointOne k).eval 0=0
  exact RitzPk.Strip.endpointOne_zero k

theorem EndpointCalibration.Kone_one (hk : 0 < k) (C : EndpointCalibration k) :
    lineValue C.Kone 1=endpointDimension k := by
  rw [C.Kone_unique hk (recoveredEndpointCalibration k hk)]
  change (RitzPk.Strip.endpointOne k).eval 1=(k:ℝ)*(k+1:ℝ)
  exact RitzPk.Strip.endpointOne_one k hk

theorem sourceState_shortScaleInv (C : EndpointCalibration k) (alpha u : ℝ) :
    shortScaleInv u (sourceState C alpha)=sourceState C alpha := by
  simp [shortScaleInv,sourceState]

/-- Exact raw complete edge velocity. The common physical component
must be restored before any whole-edge identification is made. -/
theorem sourceVelocity_raw (hk : 0 < k) (C : EndpointCalibration k) (e : Fin 4) :
    velocityRawEdge hk (sourceState C alpha) (lineValue C.Kone alpha) e=sourceVelocity C hk e := by
  apply lineValue_injective
  funext t
  fin_cases e
  · change (lineValue C.Kone t-lineValue C.Kone alpha)+lineValue C.Kone alpha=lineValue C.Kone t
    ring
  · change (0+(lineValue C.Kone 0-lineValue C.Kone alpha))+lineValue C.Kone alpha=0
    rw [C.Kone_zero hk]
    ring
  · change ((0+(lineValue C.Kone 0-lineValue C.Kone alpha))-0)+lineValue C.Kone alpha=0
    rw [C.Kone_zero hk]
    ring
  · change lineValue (lineEndpointAffine hk
        (lineValue C.Kone 1-lineValue C.Kone alpha)
        ((lineValue C.Kone 0-lineValue C.Kone alpha)-0)) t+0+
      lineValue C.Kone alpha=lineValue (lineEndpointAffine hk (endpointDimension k) 0) t
    rw [C.Kone_zero hk,C.Kone_one hk]
    simp only [lineEndpointAffine,lineValue,linePoint]
    ring

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def fullSourceVariation (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (C : EndpointCalibration k) : R.geometry.Gauge R.traceGeometry k :=
  R.normalizedVelocityTrial hk strip he hsg 0 (sourceState C alpha) (lineValue C.Kone alpha)

theorem fullSourceVariation_root (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (C : EndpointCalibration k) :
    (R.response k hk).root (R.fullSourceVariation hk strip he hsg C)=0 := by
  rw [fullSourceVariation,R.normalizedVelocityTrial_root,map_zero]

theorem fullSourceVariation_central_child (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (C : EndpointCalibration k) :
    (R.response k hk).child (R.childIndex 0) (R.fullSourceVariation hk strip he hsg C)=
      p.epsilon • R.normalizedRoot hk (sourceState C alpha) := by
  rw [fullSourceVariation,R.normalizedVelocityTrial_central_child,zero_add,map_smul]

theorem fullSourceVariation_receiver_child (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (C : EndpointCalibration k) :
    (R.response k hk).child (R.childIndex 1) (R.fullSourceVariation hk strip he hsg C)=0 :=
  R.normalizedVelocityTrial_receiver_child hk strip he hsg _ _ _

/-- All four entire raw central traces, including the same physical
offset on every edge. The test is not only a class in the quotient. -/
theorem fullSourceVariation_raw_central_edge (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (C : EndpointCalibration k) (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    R.geometry.rawChild R.traceGeometry k (R.childIndex 0)
      (R.fullSourceVariation hk strip he hsg C) ⟨edgePoint p e t,R.edge_mem e t ht⟩=
        p.epsilon*lineValue (sourceVelocity C hk e) t := by
  have hraw := velocityTrialModelGauge_raw_central R hk strip he hsg
    (shortScaleInv p.u (0 : PlanarState k alpha))
    (shortScaleInv p.u (sourceState C alpha)) (lineValue C.Kone alpha)
    ⟨edgePoint p e t,R.edge_mem e t ht⟩
  simp only [map_zero,sourceState_shortScaleInv,zero_add,map_smul] at hraw
  have hcoord := (physicalCoordinates R hk).wholeEdge (sourceState C alpha) e t ht
  change _=p.epsilon*lineValue (sourceVelocity C hk e) t
  rw [show R.fullSourceVariation hk strip he hsg C=
      velocityTrialModelGauge R hk strip he hsg 0 (sourceState C alpha) (lineValue C.Kone alpha) by
    simp only [fullSourceVariation,normalizedVelocityTrial,map_zero,sourceState_shortScaleInv]]
  rw [hraw]
  change p.epsilon*((physicalCoordinates R hk).equiv.symm (sourceState C alpha)).val
      ⟨edgePoint p e t,R.edge_mem e t ht⟩+p.epsilon*lineValue C.Kone alpha=_
  rw [hcoord,← sourceVelocity_raw (alpha := alpha) hk C e]
  change p.epsilon*lineValue (physicalTrialEdgeTrace hk (sourceState C alpha) e) t+
      p.epsilon*lineValue C.Kone alpha=
    p.epsilon*(lineValue (physicalTrialEdgeTrace hk (sourceState C alpha) e) t+lineValue C.Kone alpha)
  ring

theorem loaded_two_child_pair (A : RealAction (R.geometry.Trace R.traceGeometry k))
    (U V : R.geometry.Gauge R.traceGeometry k) :
    (R.response k hk).loaded A U V=(R.response k hk).bare U V+
      A ((R.response k hk).child (R.childIndex 0) U) ((R.response k hk).child (R.childIndex 0) V)+
      A ((R.response k hk).child (R.childIndex 1) U) ((R.response k hk).child (R.childIndex 1) V) := by
  have hweight (i : Fin R.geometry.count) : (R.response k hk).weight i=1 := by
    change (R.geometry.child i).ratio^(2-2)=1
    simp
  have hsum : (∑ i : Fin R.geometry.count, (R.response k hk).weight i*
      A ((R.response k hk).child i U) ((R.response k hk).child i V))=
      ∑ i : Fin 2, A ((R.response k hk).child (R.childIndex i) U)
        ((R.response k hk).child (R.childIndex i) V) := by
    apply Fintype.sum_equiv R.childIndex.symm
    intro i
    rw [hweight,R.childIndex.apply_symm_apply,one_mul]
  rw [ResponseFrame.loaded_apply,hsum,Fin.sum_univ_two]
  ring

def fullSourceVariationalRow (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (C : EndpointCalibration k) : Module.Dual ℝ (PlanarState k alpha) :=
  ((1-alpha)*p.u/p.epsilon) •
    (((R.response k hk).bare.flip (R.fullSourceVariation hk strip he hsg C)).comp
      (R.normalizedMinimizerLinear hk))

/-- Exact first variation with the full physical source field. The
central child, rather than the root state, is present before expansion. -/
theorem fullSourceVariationalRow_exact (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (C : EndpointCalibration k) (x : PlanarState k alpha) :
    R.fullSourceVariationalRow hk strip he hsg C x=
      -(1-alpha)*R.normalizedCap hk
        (R.normalizedTrace hk ((R.response k hk).child (R.childIndex 0) (R.normalizedMinimizer hk x)))
        (sourceState C alpha) := by
  let F := R.response k hk
  let S := F.stationaryResponse
  let W := R.fullSourceVariation hk strip he hsg C
  have hstat : F.loaded S.S (R.normalizedMinimizer hk x) W=0 :=
    finiteFibreLift_stationary (F.loaded S.S) F.root F.zeroChild
      (F.loaded_kernel_positive S.S S.psd) (R.normalizedRoot hk x) W
      (R.fullSourceVariation_root hk strip he hsg C)
  rw [R.loaded_two_child_pair hk,R.fullSourceVariation_central_child,
    R.fullSourceVariation_receiver_child] at hstat
  simp only [map_smul,smul_eq_mul,map_zero,add_zero] at hstat
  rw [R.normalizedCap_apply,R.normalizedRoot_normalizedTrace]
  change ((1-alpha)*p.u/p.epsilon)*F.bare (R.normalizedMinimizer hk x) W=
    -(1-alpha)*(p.u*S.S (F.child (R.childIndex 0) (R.normalizedMinimizer hk x))
      (R.normalizedRoot hk (sourceState C alpha)))
  have hbare : F.bare (R.normalizedMinimizer hk x) W=
      -p.epsilon*S.S (F.child (R.childIndex 0) (R.normalizedMinimizer hk x))
        (R.normalizedRoot hk (sourceState C alpha)) := by linarith
  rw [hbare]
  field_simp [R.positive.epsilon_pos.ne']

/-- The only root-cap discrepancy in this exact variational row is
epsilon times the full central-velocity pairing. No raw common mode
has been deleted to obtain the formula. -/
theorem fullSourceVariationalRow_error (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (C : EndpointCalibration k) (x : PlanarState k alpha) :
    R.fullSourceVariationalRow hk strip he hsg C x+
      (1-alpha)*R.normalizedCap hk x (sourceState C alpha)=
      -(1-alpha)*p.epsilon*R.normalizedCap hk
        (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)) (sourceState C alpha) := by
  rw [R.fullSourceVariationalRow_exact,R.normalizedCentralTrace_update hk x,
    map_add (R.normalizedCap hk),map_smul (R.normalizedCap hk),LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end PhysicalModel
end RitzPk.Completion.Planar
