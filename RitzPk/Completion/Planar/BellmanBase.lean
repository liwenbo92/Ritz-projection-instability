import RitzPk.Completion.Planar.Controls
import RitzPk.Completion.Planar.PhysicalScale
import RitzPk.Completion.Planar.CapCompactness
import RitzPk.Completion.Planar.BellmanStability
import RitzPk.Completion.Planar.PhysicalSequences
import RitzPk.Completion.Planar.FiniteTrialBudget
import RitzPk.Completion.Planar.ReceiverBoundary
import RitzPk.Completion.Planar.ReceiverInterpolation
import RitzPk.Completion.Planar.FullTrialModel
import RitzPk.Completion.Planar.FullTrialEnergy
import RitzPk.Completion.Planar.ReceiverEnergy
import RitzPk.Completion.Planar.SignedGeometry
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The attained physical Bellman limit

The normalized caps below are computed from each actual stationary response.
The limit contract states both recovery and lower inequalities and convergence
of actual minimizing controls. A formal algebraic square, by itself, cannot
inhabit this contract. Its producer remains an explicit physical proof leaf.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def normalizedTrace : R.geometry.Trace R.traceGeometry k →ₗ[ℝ] PlanarState k alpha :=
  (shortScale p.u).comp (physicalCoordinates R hk).equiv.toLinearMap

def normalizedRoot : PlanarState k alpha →ₗ[ℝ] R.geometry.Trace R.traceGeometry k :=
  (physicalCoordinates R hk).equiv.symm.toLinearMap.comp (shortScaleInv p.u)

def normalizedCap : RealAction (PlanarState k alpha) :=
  p.u • pullAction (R.response k hk).stationaryResponse.S (R.normalizedRoot hk)

theorem normalizedTrace_normalizedRoot (x : PlanarState k alpha) :
    R.normalizedTrace hk (R.normalizedRoot hk x) = x := by
  change shortScale p.u ((physicalCoordinates R hk).equiv
    ((physicalCoordinates R hk).equiv.symm (shortScaleInv p.u x))) = x
  rw [LinearEquiv.apply_symm_apply]
  exact (shortScale_inverse p.u R.positive.u_pos x).1

theorem normalizedRoot_normalizedTrace (z : R.geometry.Trace R.traceGeometry k) :
    R.normalizedRoot hk (R.normalizedTrace hk z) = z := by
  change (physicalCoordinates R hk).equiv.symm
    (shortScaleInv p.u (shortScale p.u ((physicalCoordinates R hk).equiv z))) = z
  rw [(shortScale_inverse p.u R.positive.u_pos ((physicalCoordinates R hk).equiv z)).2,
    LinearEquiv.symm_apply_apply]

theorem normalizedCap_apply (x y : PlanarState k alpha) :
    R.normalizedCap hk x y = p.u * (R.response k hk).stationaryResponse.S
      (R.normalizedRoot hk x) (R.normalizedRoot hk y) := by
  simp [normalizedCap, LinearMap.smul_apply, smul_eq_mul]

theorem normalizedCap_symmetric : actionSymmetric (R.normalizedCap hk) :=
  actionSymmetric_smul _
    (pullAction_symm _ (R.response k hk).stationaryResponse.symm _) _

theorem normalizedCap_nonnegative : actionPSD (R.normalizedCap hk) :=
  actionPSD_smul _ (pullAction_psd _ (R.response k hk).stationaryResponse.psd _)
    _ R.positive.u_pos.le

/-- The actual trace load corresponding to a normalized full-state form.
Both changes of coordinates are inverses on the complete trace quotient. -/
def denormalizedCap (V : RealAction (PlanarState k alpha)) :
    RealAction (R.geometry.Trace R.traceGeometry k) :=
  p.u⁻¹ • pullAction V (R.normalizedTrace hk)

theorem denormalizedCap_symmetric (V : RealAction (PlanarState k alpha))
    (hV : actionSymmetric V) : actionSymmetric (R.denormalizedCap hk V) :=
  actionSymmetric_smul _ (pullAction_symm _ hV _) _

theorem denormalizedCap_nonnegative (V : RealAction (PlanarState k alpha))
    (hV : actionPSD V) : actionPSD (R.denormalizedCap hk V) :=
  actionPSD_smul _ (pullAction_psd _ hV _) _ (inv_nonneg.mpr R.positive.u_pos.le)

theorem normalize_denormalizedCap (V : RealAction (PlanarState k alpha))
    (x y : PlanarState k alpha) :
    p.u * R.denormalizedCap hk V (R.normalizedRoot hk x) (R.normalizedRoot hk y) =
      V x y := by
  change p.u * (p.u⁻¹ * V (R.normalizedTrace hk (R.normalizedRoot hk x))
    (R.normalizedTrace hk (R.normalizedRoot hk y))) = V x y
  rw [R.normalizedTrace_normalizedRoot, R.normalizedTrace_normalizedRoot,
    ← mul_assoc, mul_inv_cancel₀ (ne_of_gt R.positive.u_pos), one_mul]

/-- The receiver energy is the actual eight-cell energy of
the constructed full-degree extension, in the inherited normalization. -/
def normalizedReceiverTrialEnergy (strip : FullStripLift k)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) : ℝ :=
  p.u*receiverInteriorEnergy hk strip R.positive hsg (shortScaleInv p.u x)

/-- The actual response comparison has no assumed trial field. The
receiver term is estimated separately on a fixed reference mesh by
receiverInteriorEnergy_normalized_ordered_bound. All terms here are tied
to the complete physical trial and its exact central update. -/
theorem finite_trial_response_upper (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (V : RealAction (PlanarState k alpha)) (hVs : actionSymmetric V) (hV : actionPSD V)
    (x : PlanarState k alpha) :
    p.u*((R.response k hk).response (R.denormalizedCap hk V)
      (R.denormalizedCap_nonnegative hk V hV) (R.normalizedRoot hk x) (R.normalizedRoot hk x)) ≤
      normalizedRetainedCollarEnergy hk strip R.positive x+
        R.normalizedReceiverTrialEnergy hk strip hsg x+
        V (physicalTrialCentralState hk p.eta p.epsilon x)
          (physicalTrialCentralState hk p.eta p.epsilon x) := by
  have h := mul_le_mul_of_nonneg_left
    (fullTrial_response_upper R hk strip he hsg (R.denormalizedCap hk V)
      (R.denormalizedCap_symmetric hk V hVs) (R.denormalizedCap_nonnegative hk V hV)
      (shortScaleInv p.u x)) R.positive.u_pos.le
  rw [← physicalTrialCentralState_shortScaleInv] at h
  change p.u*((R.response k hk).response (R.denormalizedCap hk V)
      (R.denormalizedCap_nonnegative hk V hV) (R.normalizedRoot hk x) (R.normalizedRoot hk x)) ≤
    p.u*(retainedCollarEnergy hk strip R.positive (shortScaleInv p.u x)+
      receiverInteriorEnergy hk strip R.positive hsg (shortScaleInv p.u x)+
      R.denormalizedCap hk V
        (R.normalizedRoot hk (physicalTrialCentralState hk p.eta p.epsilon x))
        (R.normalizedRoot hk (physicalTrialCentralState hk p.eta p.epsilon x))) at h
  rw [mul_add,mul_add,R.normalize_denormalizedCap] at h
  exact h

def normalizedMinimizer (x : PlanarState k alpha) : R.geometry.Gauge R.traceGeometry k :=
  (R.response k hk).lift (R.response k hk).stationaryResponse.S
    (R.response k hk).stationaryResponse.psd (R.normalizedRoot hk x)

def normalizedCentralVelocity (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k) : PlanarState k alpha :=
  p.epsilon⁻¹ • (shortScale p.u
    ((physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 0) U))-x)

def finiteResidual (x : PlanarState k alpha) (U : R.geometry.Gauge R.traceGeometry k) : ℝ :=
  (p.u/p.epsilon)*((R.response k hk).loaded (R.response k hk).stationaryResponse.S U U-
    (R.response k hk).stationaryResponse.S (R.normalizedRoot hk x) (R.normalizedRoot hk x))

theorem normalizedMinimizer_root (x : PlanarState k alpha) :
    (R.response k hk).root (R.normalizedMinimizer hk x) = R.normalizedRoot hk x :=
  (R.response k hk).lift_trace _ _ _

theorem finiteResidual_minimizer (x : PlanarState k alpha) :
    R.finiteResidual hk x (R.normalizedMinimizer hk x) = 0 := by
  have hf := congrArg (fun A : RealAction (R.geometry.Trace R.traceGeometry k) =>
    A (R.normalizedRoot hk x) (R.normalizedRoot hk x)) (R.response k hk).stationaryResponse.fixed
  change (R.response k hk).loaded (R.response k hk).stationaryResponse.S
    (R.normalizedMinimizer hk x) (R.normalizedMinimizer hk x) =
    (R.response k hk).stationaryResponse.S (R.normalizedRoot hk x) (R.normalizedRoot hk x) at hf
  unfold finiteResidual
  rw [hf,sub_self,mul_zero]

theorem finiteResidual_nonnegative (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U = R.normalizedRoot hk x) :
    0 ≤ R.finiteResidual hk x U := by
  have hm := ((R.response k hk).lift_minimizes
    (R.response k hk).stationaryResponse.S (R.response k hk).stationaryResponse.symm
    (R.response k hk).stationaryResponse.psd (R.normalizedRoot hk x)).2 U hU
  have hf := congrArg (fun A : RealAction (R.geometry.Trace R.traceGeometry k) =>
    A (R.normalizedRoot hk x) (R.normalizedRoot hk x)) (R.response k hk).stationaryResponse.fixed
  change (R.response k hk).loaded (R.response k hk).stationaryResponse.S
    (R.normalizedMinimizer hk x) (R.normalizedMinimizer hk x) =
    (R.response k hk).stationaryResponse.S (R.normalizedRoot hk x) (R.normalizedRoot hk x) at hf
  change (R.response k hk).loaded (R.response k hk).stationaryResponse.S
    (R.normalizedMinimizer hk x) (R.normalizedMinimizer hk x) ≤ _ at hm
  unfold finiteResidual
  apply mul_nonneg (div_nonneg R.positive.u_pos.le R.positive.epsilon_pos.le)
  exact sub_nonneg.mpr (hf.symm.trans_le hm)

end PhysicalModel

/-- Supersolution comparison uses the actual recovered monotone response
iteration. It is available before taking any singular-parameter subsequence. -/
theorem stationary_le_supersolution
    {H X ι : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype ι]
    (F : ResponseFrame H X ι) (A : RealAction X) (hAs : actionSymmetric A)
    (hA : actionPSD A) (hupper : actionLE (F.response A hA) A) :
    actionLE F.stationaryResponse.S A := by
  have hi : ∀ n : ℕ, actionLE (F.iterateForms n) A := by
    intro n
    induction n with
    | zero =>
      intro x
      simpa [ResponseFrame.iterateForms, ResponseFrame.iterate] using hA x
    | succ n ih =>
      intro x
      exact (F.response_mono (F.iterate_symm n) hAs (F.iterate n).property hA ih x).trans
        (hupper x)
  intro x
  change F.limitForm x x ≤ A x x
  rw [ResponseFrame.limitForm, actionLimit_diag, actionLimitDiagonal]
  exact ciSup_le (fun n => hi n x)

/-- The finite strict supersolution is produced on the complete state
before selecting a convergent cap subsequence. Its inequality concerns the
actual response map with the full denormalized trace load. The cap bound is
derived below rather than supplied as a field in this record. -/
structure PreparedPhysicalCaps (hk : 0 < k) where
  sequence : PhysicalSequence alpha
  V : RealAction (PlanarState k alpha)
  symmetric : actionSymmetric V
  nonnegative : actionPSD V
  margin : ℝ
  margin_pos : 0 < margin
  strict_response : ∀ j z,
    ((sequence.model j).response k hk).response
      ((sequence.model j).denormalizedCap hk V)
      ((sequence.model j).denormalizedCap_nonnegative hk V nonnegative) z z ≤
    (sequence.model j).denormalizedCap hk V z z -
      ((sequence.parameters j).epsilon/(sequence.parameters j).u)*margin*
        stateSq ((sequence.model j).normalizedTrace hk z)

theorem PreparedPhysicalCaps.cap_le (hk : 0 < k)
    (C : PreparedPhysicalCaps (alpha := alpha) hk) (j : ℕ) :
    actionLE ((C.sequence.model j).normalizedCap hk) C.V := by
  let R := C.sequence.model j
  have hu := R.positive.u_pos
  have he := R.positive.epsilon_pos
  have hs : actionLE ((R.response k hk).response (R.denormalizedCap hk C.V)
      (R.denormalizedCap_nonnegative hk C.V C.nonnegative))
      (R.denormalizedCap hk C.V) := by
    intro z
    have h := C.strict_response j z
    have hn : 0 ≤ ((C.sequence.parameters j).epsilon/(C.sequence.parameters j).u)*
        C.margin*stateSq (R.normalizedTrace hk z) :=
      mul_nonneg (mul_nonneg (div_nonneg he.le hu.le) C.margin_pos.le) (stateSq_nonneg _)
    linarith
  have hb := stationary_le_supersolution (R.response k hk) (R.denormalizedCap hk C.V)
    (R.denormalizedCap_symmetric hk C.V C.symmetric)
    (R.denormalizedCap_nonnegative hk C.V C.nonnegative) hs
  intro x
  have h := mul_le_mul_of_nonneg_left (hb (R.normalizedRoot hk x)) hu.le
  simpa only [← R.normalizedCap_apply, R.normalize_denormalizedCap] using h

theorem PreparedPhysicalCaps.cap_subsequence (hk : 0 < k)
    (C : PreparedPhysicalCaps (alpha := alpha) hk) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ P : RealAction (PlanarState k alpha),
      actionSymmetric P ∧ actionPSD P ∧ actionLE P C.V ∧
      ∀ x y, Tendsto (fun j => (C.sequence.model (σ j)).normalizedCap hk x y)
        atTop (𝓝 (P x y)) := by
  exact exists_stateAction_subsequence
    (fun j => (C.sequence.model j).normalizedCap hk) C.V C.nonnegative
    (fun j => (C.sequence.model j).normalizedCap_symmetric hk)
    (fun j => (C.sequence.model j).normalizedCap_nonnegative hk)
    (C.cap_le hk)

/-- The actual retained-collar supersolution form is selected before any
ordered tolerance functions. Later analytic budgets may depend on this
fixed form without changing it or assuming a cap bound for another tuple.
The proof is the complete finite trial construction; every later model is
chosen at its actual ordered tuple. -/
theorem physicalCapPreparation_fixed_form_exists (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) :
    ∃ V : RealAction (PlanarState k alpha), actionSymmetric V ∧ actionPSD V ∧
      ∀ T : OrderedPhysicalTolerances,
        ∃ C : PreparedPhysicalCaps (alpha := alpha) hk,
          C.V=V ∧
          (∀ j, RitzPk.PlanarGeometry.FullSigns alpha (C.sequence.parameters j).u
            (C.sequence.parameters j).eta (C.sequence.parameters j).zeta (C.sequence.parameters j).epsilon) ∧
          (∀ j, (C.sequence.parameters j).epsilon ≤ 1/4) ∧
          ∀ j, OrderedPhysicalBounds T j (C.sequence.parameters j) := by

  classical
  obtain ⟨V,hVs,hVp,margin,hm,hcollar⟩ :=
    retainedCentralTrial_strict_budget_exists hk strip ha ha'
  have hV : actionPSD V := actionPositive_psd V hVp
  refine ⟨V,hVs,hV,?_⟩
  intro T
  obtain ⟨U,hU,huChoose⟩ := signedGeometryWindow_exists hgeometry
  have hstage (j : ℕ) : ∃ p : Parameters, ∃ R : PhysicalModel alpha p,
      OrderedPhysicalBounds T j p ∧
      RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon ∧
      p.epsilon ≤ 1/4 ∧ ∀ x : PlanarState k alpha,
        p.u*((R.response k hk).response (R.denormalizedCap hk V)
          (R.denormalizedCap_nonnegative hk V hV) (R.normalizedRoot hk x) (R.normalizedRoot hk x)) ≤
          V x x-p.epsilon*(margin/4)*stateSq x := by
    have hscale := physicalSequenceScale_pos j
    obtain ⟨u,hu,huB⟩ := exists_between (lt_min hU (lt_min (T.uTol_pos j) hscale))
    have huU : u < U := huB.trans_le (min_le_left _ _)
    have huT : u < T.uTol j :=
      (huB.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hur : u < physicalSequenceScale j :=
      (huB.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    obtain ⟨H,hH,hetaChoose⟩ := huChoose u hu huU
    obtain ⟨eta,heta,hetaB⟩ := exists_between
      (lt_min hH (lt_min (physicalCapEtaWindow_positive ha')
        (lt_min (T.etaTol_pos j u hu) (mul_pos hu hscale))))
    have hetaH : eta < H := hetaB.trans_le (min_le_left _ _)
    have hetaCap : eta < physicalCapEtaWindow alpha :=
      (hetaB.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hetaRest := (hetaB.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hetaT : eta < T.etaTol j u := hetaRest.trans_le (min_le_left _ _)
    have hetaUr : eta < u*physicalSequenceScale j := hetaRest.trans_le (min_le_right _ _)
    have hetar : eta/u < physicalSequenceScale j :=
      (div_lt_iff₀ hu).mpr (by simpa only [mul_comm] using hetaUr)
    obtain ⟨Ccollar,hCc,hcollarBound⟩ := hcollar u eta
    obtain ⟨Z,hZ,hzetaChoose⟩ := hetaChoose eta heta hetaH
    obtain ⟨zeta,hzeta,hzetaB⟩ := exists_between
      (lt_min hZ (lt_min (T.zetaTol_pos j u eta hu heta) hscale))
    have hzetaZ : zeta < Z := hzetaB.trans_le (min_le_left _ _)
    have hzetaT : zeta < T.zetaTol j u eta :=
      (hzetaB.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hzetar : zeta < physicalSequenceScale j :=
      (hzetaB.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    obtain ⟨B,hB,hepsilonChoose⟩ := hzetaChoose zeta hzeta hzetaZ
    let q : Parameters := ⟨u,eta,zeta,B/2⟩
    have hq : 0 < q.epsilon := by dsimp [q]; linarith
    have hqB : q.epsilon < B := by dsimp [q]; linarith
    have hqsg : RitzPk.PlanarGeometry.FullSigns alpha q.u q.eta q.zeta q.epsilon :=
      (hepsilonChoose q.epsilon hq hqB).1
    obtain ⟨Creceiver,hCr,hreceiverBound⟩ :=
      receiverInteriorEnergy_normalized_ordered_bound hk strip q hq hqsg
    have hCc0 : 0 < Ccollar := by linarith
    have hCr0 : 0 < Creceiver := by linarith
    obtain ⟨epsilon,hepsilon,hepsilonB⟩ := exists_between
      (lt_min hB (lt_min hq (lt_min (by norm_num : (0:ℝ) < 1/4)
        (lt_min (div_pos hm (by positivity : 0 < 2*Ccollar))
          (lt_min (div_pos hm (by positivity : 0 < 4*Creceiver))
            (lt_min (T.epsilonTol_pos j u eta zeta hu heta hzeta) hscale))))))
    have heB : epsilon < B := hepsilonB.trans_le (min_le_left _ _)
    have heq : epsilon < q.epsilon :=
      (hepsilonB.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have heRest := (hepsilonB.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hequarter : epsilon < 1/4 := heRest.trans_le (min_le_left _ _)
    have heBudget := heRest.trans_le (min_le_right _ _)
    have heCollar : epsilon < margin/(2*Ccollar) := heBudget.trans_le (min_le_left _ _)
    have heLast := heBudget.trans_le (min_le_right _ _)
    have heReceiver : epsilon < margin/(4*Creceiver) := heLast.trans_le (min_le_left _ _)
    have heFinal := heLast.trans_le (min_le_right _ _)
    have heT : epsilon < T.epsilonTol j u eta zeta := heFinal.trans_le (min_le_left _ _)
    have her : epsilon < physicalSequenceScale j := heFinal.trans_le (min_le_right _ _)
    obtain ⟨hsg,⟨R⟩⟩ := hepsilonChoose epsilon hepsilon heB
    let p : Parameters := ⟨u,eta,zeta,epsilon⟩
    refine ⟨p,R,⟨huT,hetaT,hzetaT,heT,hur,hetar,hzetar,her⟩,hsg,hequarter.le,?_⟩
    intro x
    have hc := hcollarBound p R.positive rfl rfl hetaCap.le hequarter.le heCollar.le x
    have hr := hreceiverBound p R.positive hsg rfl rfl rfl heq hequarter.le x
    have hresp := R.finite_trial_response_upper hk strip hequarter.le hsg V hVs hV x
    have hwidth : Creceiver*p.epsilon ≤ margin/4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 4*Creceiver)).mp heReceiver.le
      change epsilon*(4*Creceiver) ≤ margin at h
      dsimp [p]
      linarith only [h]
    have hcharge := mul_le_mul_of_nonneg_right hwidth
      (mul_nonneg R.positive.epsilon_pos.le (stateSq_nonneg x))
    change R.normalizedReceiverTrialEnergy hk strip hsg x ≤
      Creceiver*p.epsilon^2*stateSq x at hr
    linarith only [hc,hr,hresp,hcharge]
  choose params models hbounds hsigns hquarters hstrict using hstage
  let Q : PhysicalSequence alpha := {
    parameters := params
    model := models
    u_zero := squeeze_zero (fun j => (models j).positive.u_pos.le)
      (fun j => (hbounds j).u_scale.le) physicalSequenceScale_zero
    eta_over_u_zero := squeeze_zero
      (fun j => div_nonneg (models j).positive.eta_pos.le (models j).positive.u_pos.le)
      (fun j => (hbounds j).eta_ratio_scale.le) physicalSequenceScale_zero
    epsilon_zero := squeeze_zero (fun j => (models j).positive.epsilon_pos.le)
      (fun j => (hbounds j).epsilon_scale.le) physicalSequenceScale_zero }
  let C : PreparedPhysicalCaps (alpha := alpha) hk := {
    sequence := Q, V := V, symmetric := hVs, nonnegative := hV,
    margin := margin/4, margin_pos := by positivity, strict_response := by
      intro j z
      let x := (models j).normalizedTrace hk z
      have h := hstrict j x
      have hroot : (models j).normalizedRoot hk x=z :=
        (models j).normalizedRoot_normalizedTrace hk z
      rw [hroot] at h
      have hnorm : (params j).u*(models j).denormalizedCap hk V z z=V x x := by
        simpa only [hroot] using (models j).normalize_denormalizedCap hk V x x
      have hwidth : (params j).u*
          (((params j).epsilon/(params j).u)*(margin/4)*stateSq x)=
            (params j).epsilon*(margin/4)*stateSq x := by
        field_simp [(models j).positive.u_pos.ne'] <;> ring
      change ((models j).response k hk).response ((models j).denormalizedCap hk V)
          ((models j).denormalizedCap_nonnegative hk V hV) z z ≤
        (models j).denormalizedCap hk V z z-
          ((params j).epsilon/(params j).u)*(margin/4)*stateSq x
      apply (mul_le_mul_iff_right₀ (models j).positive.u_pos).mp
      rw [mul_sub,hnorm,hwidth]
      exact h }
  exact ⟨C,rfl,hsigns,hquarters,hbounds⟩

/-- The historical ordered-budget interface specializes the stronger
fixed-form construction. Its original public statement is unchanged. -/
theorem physicalCapPreparation_exists_ordered (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) (T : OrderedPhysicalTolerances) :
    ∃ C : PreparedPhysicalCaps (alpha := alpha) hk,
      ∀ j, OrderedPhysicalBounds T j (C.sequence.parameters j) := by
  obtain ⟨V,hVs,hV,hchoose⟩ :=
    physicalCapPreparation_fixed_form_exists k hk alpha ha ha' hgeometry strip
  obtain ⟨C,hCV,hsigns,hquarters,hbounds⟩ := hchoose T
  exact ⟨C,hbounds⟩

theorem physicalCapPreparation_exists (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) :
    Nonempty (PreparedPhysicalCaps (alpha := alpha) hk) := by
  obtain ⟨C,_⟩ := physicalCapPreparation_exists_ordered k hk alpha ha ha' hgeometry strip
    OrderedPhysicalTolerances.unit
  exact ⟨C⟩

/-- Coefficient convergence in the complete fixed state space. -/
def StateConverges (x : ℕ → PlanarState k alpha) (y : PlanarState k alpha) : Prop :=
  ∀ block a, Tendsto (fun j => stateCoefficient (x j) block a) atTop
    (𝓝 (stateCoefficient y block a))

/-- Raw physical variational data, prior to Bellman value verification.
No PSD/symmetry axiom or attained residual equation is included: these are
derived from the actual cap limits and the two variational inequalities. -/
structure PhysicalAsymptotics (hk : 0 < k) (sequence : PhysicalSequence alpha) where
  P : RealAction (PlanarState k alpha)
  cap_converges : ∀ x y, Tendsto
    (fun j => (sequence.model j).normalizedCap hk x y) atTop (𝓝 (P x y))
  minimizing_controls : ∀ x, ∃ v : PlanarState k alpha,
    LegalVelocity hk x v ∧
    StateConverges (fun j => (sequence.model j).normalizedCentralVelocity hk x
      ((sequence.model j).normalizedMinimizer hk x)) v
  characteristicConstant : ℕ → ℝ
  characteristicConstant_pos : ∀ j, 0 < characteristicConstant j
  receiverConstant : ℝ
  receiverConstant_pos : 0 < receiverConstant
  characteristic_bound : ∀ j x, coefficientSq
    ((sequence.model j).characteristicMismatch hk
      ((sequence.model j).normalizedMinimizer hk x)) ≤
    (characteristicConstant j)^2*
      (receiverConstant*(sequence.parameters j).eta/(sequence.parameters j).u)*stateSq x
  characteristic_tolerance : ∀ j, characteristicConstant j*Real.sqrt
    (receiverConstant*(sequence.parameters j).eta/(sequence.parameters j).u) ≤ 1/(j+1 : ℝ)
  contact_bias_paid_early : ∀ j t, t ∈ Icc (0:ℝ) 1 →
    |((sequence.parameters j).eta/3)*(11/4-2*((sequence.parameters j).u+
      (1-(sequence.parameters j).u)*t))| ≤ 1/(j+1 : ℝ)
  lower : ∀ x (U : ∀ j, (sequence.model j).geometry.Gauge
      (sequence.model j).traceGeometry k) v L,
    (∀ j, ((sequence.model j).response k hk).root (U j) =
      (sequence.model j).normalizedRoot hk x) →
    StateConverges (fun j => (sequence.model j).normalizedCentralVelocity hk x (U j)) v →
    Tendsto (fun j => (sequence.model j).finiteResidual hk x (U j)) atTop (𝓝 L) →
    LegalVelocity hk x v → runningCost hk x v+2*P x v ≤ L
  recovery : ∀ x v, LegalVelocity hk x v →
    ∃ U : ∀ j, (sequence.model j).geometry.Gauge (sequence.model j).traceGeometry k,
    (∀ j, ((sequence.model j).response k hk).root (U j) =
      (sequence.model j).normalizedRoot hk x) ∧
    StateConverges (fun j => (sequence.model j).normalizedCentralVelocity hk x (U j)) v ∧
    Tendsto (fun j => (sequence.model j).finiteResidual hk x (U j)) atTop
      (𝓝 (runningCost hk x v+2*P x v))

namespace PhysicalAsymptotics
variable (hk : 0 < k) {sequence : PhysicalSequence alpha}
  (D : PhysicalAsymptotics hk sequence)

theorem symmetric : actionSymmetric D.P := by
  intro x y
  have h := D.cap_converges x y
  have he : (fun j => (sequence.model j).normalizedCap hk x y) =
      (fun j => (sequence.model j).normalizedCap hk y x) :=
    funext (fun j => (sequence.model j).normalizedCap_symmetric hk x y)
  rw [he] at h
  exact tendsto_nhds_unique h (D.cap_converges y x)

theorem nonnegative : actionPSD D.P := by
  intro x
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (D.cap_converges x x)
    (Eventually.of_forall (fun j => (sequence.model j).normalizedCap_nonnegative hk x))

/-- The upper/recovery inequality and the nonnegative *actual* finite
residual yield the lower bound on the limiting residual. -/
theorem residual_nonnegative (x v : PlanarState k alpha) (hv : LegalVelocity hk x v) :
    0 ≤ runningCost hk x v+2*D.P x v := by
  obtain ⟨U, hroot, hvelocity, hresidual⟩ := D.recovery x v hv
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hresidual
    (Eventually.of_forall (fun j =>
      (sequence.model j).finiteResidual_nonnegative hk x (U j) (hroot j)))

/-- At actual finite minimizers the residual is identically zero. The
physical lower inequality and the preceding recovery inequality therefore
give equality at a convergent complete control; no equality was assumed. -/
theorem attained_minimizing_controls (x : PlanarState k alpha) :
    ∃ v : PlanarState k alpha, LegalVelocity hk x v ∧
      StateConverges (fun j => (sequence.model j).normalizedCentralVelocity hk x
        ((sequence.model j).normalizedMinimizer hk x)) v ∧
      runningCost hk x v+2*D.P x v = 0 := by
  obtain ⟨v, hv, hvelocity⟩ := D.minimizing_controls x
  have hzero : Tendsto (fun j => (sequence.model j).finiteResidual hk x
      ((sequence.model j).normalizedMinimizer hk x)) atTop (𝓝 0) := by
    simpa only [PhysicalModel.finiteResidual_minimizer] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hl := D.lower x (fun j => (sequence.model j).normalizedMinimizer hk x) v 0
    (fun j => (sequence.model j).normalizedMinimizer_root hk x) hvelocity hzero hv
  exact ⟨v, hv, hvelocity, le_antisymm hl (D.residual_nonnegative hk x v hv)⟩

def attainedEquation : AttainedBellmanEquation (alpha := alpha) hk where
  P := D.P
  symmetric := D.symmetric hk
  nonnegative := D.nonnegative hk
  residual_nonnegative := D.residual_nonnegative hk
  attained_control x := by
    obtain ⟨v, hv, hvelocity, hresidual⟩ := D.attained_minimizing_controls hk x
    exact ⟨v, hv, hresidual⟩

include D in
/-- Every characteristic coefficient, including the raw common child
constant, is controlled. The rate follows from the scheduled tolerance and
the coefficient square, without any degree-uniform estimate. -/
theorem full_mismatch_zero (x : PlanarState k alpha) (a : Exponent 1 k) : Tendsto
    (fun j => (polynomialEvalEquiv 1 k).symm
      ((sequence.model j).characteristicMismatch hk
        ((sequence.model j).normalizedMinimizer hk x)) a) atTop (𝓝 0) := by
  let q : ℕ → totalDegreeSpace 1 k := fun j => (sequence.model j).characteristicMismatch hk
    ((sequence.model j).normalizedMinimizer hk x)
  have hb (j : ℕ) : |(polynomialEvalEquiv 1 k).symm (q j) a| ≤
      (1/(j+1 : ℝ))*Real.sqrt (stateSq x) := by
    let b : ℝ := D.receiverConstant*(sequence.parameters j).eta/(sequence.parameters j).u
    have hbn : 0 ≤ b := div_nonneg
      (mul_nonneg D.receiverConstant_pos.le (sequence.model j).positive.eta_pos.le)
      (sequence.model j).positive.u_pos.le
    have htn : 0 ≤ (1/(j+1 : ℝ)) := by positivity
    have hcn : 0 ≤ D.characteristicConstant j * Real.sqrt b :=
      mul_nonneg (D.characteristicConstant_pos j).le (Real.sqrt_nonneg b)
    have ht : D.characteristicConstant j * Real.sqrt b ≤ 1/(j+1 : ℝ) :=
      D.characteristic_tolerance j
    have ht2 : (D.characteristicConstant j)^2*b ≤ (1/(j+1 : ℝ))^2 := by
      calc
        _ = (D.characteristicConstant j*Real.sqrt b)^2 := by
          rw [mul_pow, Real.sq_sqrt hbn]
        _ ≤ _ := (sq_le_sq₀ hcn htn).2 ht
    have hq := (coefficient_square_le (q j) a).trans
      ((D.characteristic_bound j x).trans
        (mul_le_mul_of_nonneg_right ht2 (stateSq_nonneg x)))
    have hs : ((1/(j+1 : ℝ))*Real.sqrt (stateSq x))^2 =
        (1/(j+1 : ℝ))^2*stateSq x := by rw [mul_pow, Real.sq_sqrt (stateSq_nonneg x)]
    have hn := mul_nonneg htn (Real.sqrt_nonneg (stateSq x))
    apply abs_le_of_sq_le_sq _ hn
    rw [hs]
    exact hq
  have hlim : Tendsto (fun j : ℕ => (1/(j+1 : ℝ))*Real.sqrt (stateSq x))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.sqrt (stateSq x))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [neg_zero] using hlim.neg) hlim
    (fun j => (abs_le.mp (hb j)).1) (fun j => (abs_le.mp (hb j)).2)

end PhysicalAsymptotics

end RitzPk.Completion.Planar
