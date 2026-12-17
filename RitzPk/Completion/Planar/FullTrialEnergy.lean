import RitzPk.Completion.Planar.FullTrialModel
import RitzPk.Completion.Core.DiscreteSupersolution

/-!
# Exact physical energy and response comparison for the eighteen-cell trial

The bare energy is exactly the sum of the already estimated retained
collar energy and the energy of the actual eight-cell receiver extension.
The complete physical response is bounded by this sum plus precisely one
central child load. The receiver load vanishes only after the proved
constant-trace quotient identity. The dimension-two similarity weights
are all exactly one.

No order estimate for receiver energy is assumed or concluded here.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverInteriorEnergy (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) : ℝ :=
  matchedEnergy (receiverInteriorField hk strip hp hsg x)
    (receiverInteriorField hk strip hp hsg x)

theorem receiverInteriorEnergy_nonnegative (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) : 0 ≤ receiverInteriorEnergy hk strip hp hsg x :=
  matchedEnergy_self_nonneg _

theorem frameCellSum_split (f : Fin 18 → ℝ) :
    (∑ i, f i)=(∑ i : Fin 10, f (retainedFrameIndex i))+
      ∑ i : Fin 8, f (receiverFrameIndex i) := by
  simp [Fin.sum_univ_succ,retainedFrameIndex,receiverFrameIndex] <;> ring

theorem fullTrialField_energy (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    matchedEnergy (fullTrialField hk strip hp he hsg x)
        (fullTrialField hk strip hp he hsg x)=
      retainedCollarEnergy hk strip hp x+receiverInteriorEnergy hk strip hp hsg x := by
  simp only [receiverInteriorEnergy,matchedEnergy,real_inner_self_eq_norm_sq]
  change (∑ i : Fin 18, ∫ z in frameTriangle alpha p i,
    ‖gradient (fullTrialPolynomial hk strip hp hsg x i).val z‖^2)=_
  rw [frameCellSum_split]
  simp only [fullTrialPolynomial_retained,fullTrialPolynomial_receiver]
  rfl

theorem fullTrialModelGauge_bare (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    (R.response k hk).bare (fullTrialModelGauge R hk strip he hsg x)
        (fullTrialModelGauge R hk strip he hsg x)=
      retainedCollarEnergy hk strip R.positive x+receiverInteriorEnergy hk strip R.positive hsg x := by
  change matchedEnergy (fullTrialModelField R hk strip he hsg x)
    (fullTrialModelField R hk strip he hsg x)=_
  rw [← fullTrialField_energy hk strip R.positive he hsg x]
  unfold matchedEnergy
  apply Fintype.sum_equiv R.frameIndex.symm
  intro i
  have hcell : R.geometry.cells i=frameTriangle alpha p (R.frameIndex.symm i) := by
    rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
  simp only [hcell,fullTrialModelField]

theorem fullTrialModelGauge_loaded (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (R.geometry.Trace R.traceGeometry k)) (x : PlanarState k alpha) :
    (R.response k hk).loaded A (fullTrialModelGauge R hk strip he hsg x)
        (fullTrialModelGauge R hk strip he hsg x)=
      retainedCollarEnergy hk strip R.positive x+receiverInteriorEnergy hk strip R.positive hsg x+
        A ((physicalCoordinates R hk).equiv.symm (physicalTrialCentralState hk p.eta p.epsilon x))
          ((physicalCoordinates R hk).equiv.symm (physicalTrialCentralState hk p.eta p.epsilon x)) := by
  let U := fullTrialModelGauge R hk strip he hsg x
  have hweight (i : Fin R.geometry.count) : (R.response k hk).weight i=1 := by
    change (R.geometry.child i).ratio^(2-2)=1
    simp
  have hsum : (∑ i : Fin R.geometry.count,
      (R.response k hk).weight i*A ((R.response k hk).child i U) ((R.response k hk).child i U))=
      ∑ i : Fin 2, A ((R.response k hk).child (R.childIndex i) U)
        ((R.response k hk).child (R.childIndex i) U) := by
    apply Fintype.sum_equiv R.childIndex.symm
    intro i
    rw [hweight,R.childIndex.apply_symm_apply,one_mul]
  rw [ResponseFrame.loaded_apply,fullTrialModelGauge_bare]
  change _+(∑ i, (R.response k hk).weight i*A ((R.response k hk).child i U)
    ((R.response k hk).child i U))=_
  rw [hsum,Fin.sum_univ_two]
  dsimp [U]
  rw [fullTrialModelGauge_central_child,fullTrialModelGauge_receiver_child]
  simp

/-- Apply the actual minimization inequality to the constructed whole
root-fibre field. Every quantity on the right is physically defined. -/
theorem fullTrial_response_upper (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (R.geometry.Trace R.traceGeometry k))
    (hAs : actionSymmetric A) (hA : actionPSD A) (x : PlanarState k alpha) :
    (R.response k hk).response A hA
        ((physicalCoordinates R hk).equiv.symm x) ((physicalCoordinates R hk).equiv.symm x) ≤
      retainedCollarEnergy hk strip R.positive x+receiverInteriorEnergy hk strip R.positive hsg x+
        A ((physicalCoordinates R hk).equiv.symm (physicalTrialCentralState hk p.eta p.epsilon x))
          ((physicalCoordinates R hk).equiv.symm (physicalTrialCentralState hk p.eta p.epsilon x)) := by
  have h := (R.response k hk).response_le_trial A hAs hA
    ((physicalCoordinates R hk).equiv.symm x) (fullTrialModelGauge R hk strip he hsg x)
    (fullTrialModelGauge_root R hk strip he hsg x)
  rwa [fullTrialModelGauge_loaded] at h

end RitzPk.Completion.Planar
