import RitzPk.Completion.Planar.SourceRowSequence
import RitzPk.Completion.Planar.ReceiverRemainderSequence
import RitzPk.Completion.Planar.ReceiverAffineTrace
import RitzPk.Completion.Planar.CalibratedRowIntegration
import RitzPk.Completion.Planar.CalibratedStorage
import RitzPk.Seeds.DeterminantSpectrum

/-!
# Mixed row, actual receiver and physical trace defect

The row producer must select eta after the u-dependent anchor constant,
zeta after the contact/matrix tolerance, and epsilon after the divided
finite-width remainder tolerance. It returns the *same* physical sequence
whose normalized caps and complete minimizers have the attained limit.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- The row is valid for all q,c,H; H is not set to zero except in the
specific unforced calibration path used inside its proof. -/
theorem mixed_value_identity (hk : 0 < k) (ha : 0 < alpha) (ha' : alpha < 2/3)
    (C : EndpointCalibration k) (V : FullBellmanValue (alpha := alpha) hk)
    (q : lineAnchor k 1) (c : lineAnchor k 0)
    (H : endpointZeroBlock k (linePoint 0) (linePoint 1)) (F : lineAnchor k alpha) :
    V.P (0,q,c,H) (F,0,0,0) = lineValue q.val 0*mixedFunctional alpha F.val := by
  -- The complete short block is removed by the proved reflection argument.
  -- The canonical full q,c trajectory is calibrated against every original
  -- comparison path; its attainment follows from the actual variations.
  rw [V.mixed_pairing_remove_short hk q c H F]
  let U := calibratedUnforcedTrajectory hk ha ha' q c
  have hrow := V.row_of_null_pairing hk ha ha' U
    (calibratedStorageAction hk alpha ha')
    (by
      intro Y s hs
      exact calibratedUnforcedTrajectory_pairing_zero hk ha ha' q c s
        (Y.state s) (Y.velocity s) (Y.legal s hs)) (F,0,0,0)
  simpa only [U,calibratedUnforcedTrajectory_initial,
    calibratedStorageAction_unforced_forced] using hrow

def receiverEnergy (R : PhysicalModel alpha p)
    (U : R.geometry.Gauge R.traceGeometry k) : ℝ :=
  ∑ i : Fin 8, ∫ x in frameTriangle alpha p ⟨10+i.val,by omega⟩,
    ‖gradient (U.val.val (R.frameIndex ⟨10+i.val,by omega⟩)).val x‖^2

/-- The receiver energy in the original row contract is exactly the
actual eight-cell energy used by the complete receiver elimination. -/
theorem receiverEnergy_eq_restriction (R : PhysicalModel alpha p)
    (U : R.geometry.Gauge R.traceGeometry k) :
    receiverEnergy R U=matchedEnergy (R.receiverRestriction k U) (R.receiverRestriction k U) := by
  rw [R.receiverRestriction_energy] <;> rfl

/-- The raw moving-receiver source estimate. This record deliberately has no
source/cap pairing limit. Its consequences can therefore be used while
constructing `RowAsymptotics`, before any limiting mixed column is known. -/
structure SourceReceiverEstimate (hk : 0 < k) (C : EndpointCalibration k)
    (L : PhysicalLimit (alpha := alpha) hk) where
  sourceRow : ℕ → Module.Dual ℝ (PlanarState k alpha)
  receiverState : ℕ → PlanarState k alpha
  Cbound : ℝ
  Cbound_pos : 0 < Cbound
  receiver_bound : ∀ j, stateSq (receiverState j) ≤ Cbound
  source_row_bound : ∀ j x,
    |sourceRow j x+(1-alpha)*(L.sequence.model j).normalizedCap hk x (sourceState C alpha)| ≤
      Cbound*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x)

/-- The full receiver/source expansion. All scalar and matrix quantities
below belong to the actual finite physical aggregate of `L.sequence`.
The finite-width proof must retain the raw sourceVelocity and sourceScalar.
No normality, diagonalizability or real/simple dominant root is assumed. -/
structure RowAsymptotics (hk : 0 < k) (C : EndpointCalibration k)
    (L : PhysicalLimit (alpha := alpha) hk) where
  receiverField : ∀ j, (L.sequence.model j).geometry.Gauge
    (L.sequence.model j).traceGeometry k
  receiverState : ℕ → PlanarState k alpha
  receiverState_eq : ∀ j, receiverState j = shortScale (L.sequence.parameters j).u
    ((physicalCoordinates (L.sequence.model j) hk).equiv
      (((L.sequence.model j).response k hk).child
        ((L.sequence.model j).childIndex 1) (receiverField j)))
  sourceRow : ℕ → Module.Dual ℝ (PlanarState k alpha)
  baseline : ℕ → Module.End ℝ (PlanarState k alpha)
  affinePart : ℕ → Module.End ℝ (PlanarState k alpha)
  Cbound : ℝ
  Cbound_pos : 0 < Cbound
  receiver_energy_bound : ∀ j,
    (L.sequence.parameters j).u*receiverEnergy (L.sequence.model j) (receiverField j)+
      (L.sequence.model j).normalizedCap hk (receiverState j) (receiverState j) ≤ Cbound
  receiver_bound : ∀ j, stateSq (receiverState j) ≤ Cbound
  receiver_F_zero : ∀ a, Tendsto (fun j =>
    (polynomialEvalEquiv 1 k).symm (receiverState j).1.val a) atTop (𝓝 0)
  receiver_q_zero : Tendsto (fun j => lineValue (receiverState j).2.1.val 0) atTop (𝓝 (1/3:ℝ))
  source_row_bound : ∀ j x,
    |sourceRow j x+(1-alpha)*(L.sequence.model j).normalizedCap hk x (sourceState C alpha)| ≤
      Cbound*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x)
  baseline_bound : ∀ j, |coefficientTrace (X := PlanarState k alpha) (baseline j)| ≤ Cbound
  affine_trace : ∀ j, coefficientTrace (X := PlanarState k alpha) (affinePart j) =
    -(L.sequence.parameters j).u*(1-alpha)*(1-2*(L.sequence.parameters j).eta)*
      (1-(L.sequence.parameters j).zeta)
  trace_identity : ∀ j, physicalTraceDefect (L.sequence.model j) hk =
    coefficientTrace (X := PlanarState k alpha) (baseline j)-endpointSign k*coefficientTrace (X := PlanarState k alpha) (affinePart j)+
      (endpointSign k/(L.sequence.parameters j).u)*sourceRow j (receiverState j)
  source_receiver_limit : Tendsto (fun j => endpointSign k*sourceRow j (receiverState j)) atTop
    (𝓝 (-(1-alpha)*(endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val)/3))

namespace RowAsymptotics
variable {hk : 0 < k} {C : EndpointCalibration k}
  {L : PhysicalLimit (alpha := alpha) hk} (A : RowAsymptotics hk C L)

/-- Multiplication by the vanishing strip width kills the bounded baseline
trace. This is derived from the physical sequence and row bound, not an
extra asymptotic requirement on the physical producer. -/
theorem baseline_decay : Tendsto (fun j => (L.sequence.parameters j).u*
    coefficientTrace (X := PlanarState k alpha) (A.baseline j)) atTop (𝓝 0) := by
  have hb (j : ℕ) : ‖(L.sequence.parameters j).u*
      coefficientTrace (X := PlanarState k alpha) (A.baseline j)‖ ≤ (L.sequence.parameters j).u*A.Cbound := by
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (L.sequence.model j).positive.u_pos]
    exact mul_le_mul_of_nonneg_left (A.baseline_bound j)
      (L.sequence.model j).positive.u_pos.le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa using L.sequence.u_zero.mul_const A.Cbound

/-- The affine trace has size at most `(1-alpha)*u` for every physical
stage. In particular, no limit of zeta and no extra relation among eta,
zeta and u is needed for the u-scaled affine term to vanish. -/
theorem affine_trace_abs_le (j : ℕ) :
    |coefficientTrace (X := PlanarState k alpha) (A.affinePart j)| ≤
      (1-alpha)*(L.sequence.parameters j).u := by
  have hp := (L.sequence.model j).positive
  have ha : 0 < 1-alpha := by linarith [hp.alpha_lt]
  have he : 0 ≤ 1-2*(L.sequence.parameters j).eta := by linarith [hp.eta_lt]
  have he' : 1-2*(L.sequence.parameters j).eta ≤ 1 := by linarith [hp.eta_pos]
  have hz : 0 ≤ 1-(L.sequence.parameters j).zeta := by linarith [hp.zeta_lt]
  have hz' : 1-(L.sequence.parameters j).zeta ≤ 1 := by linarith [hp.zeta_pos]
  have hprod : (1-2*(L.sequence.parameters j).eta)*
      (1-(L.sequence.parameters j).zeta) ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he') hz,
      mul_nonneg he (sub_nonneg.mpr hz')]
  rw [A.affine_trace]
  have habs : |-(L.sequence.parameters j).u*(1-alpha)*
      (1-2*(L.sequence.parameters j).eta)*(1-(L.sequence.parameters j).zeta)| =
      (1-alpha)*(L.sequence.parameters j).u*
        ((1-2*(L.sequence.parameters j).eta)*(1-(L.sequence.parameters j).zeta)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos hp.u_pos, abs_of_pos ha, abs_of_nonneg he, abs_of_nonneg hz]
    ring
  rw [habs]
  simpa using mul_le_mul_of_nonneg_left hprod (mul_nonneg ha.le hp.u_pos.le)

theorem affine_decay : Tendsto (fun j => (L.sequence.parameters j).u*
    (endpointSign k*coefficientTrace (X := PlanarState k alpha) (A.affinePart j))) atTop (𝓝 0) := by
  have hb (j : ℕ) : ‖(L.sequence.parameters j).u*
      (endpointSign k*coefficientTrace (X := PlanarState k alpha) (A.affinePart j))‖ ≤
      (1-alpha)*((L.sequence.parameters j).u)^2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (L.sequence.model j).positive.u_pos, endpointSign_abs, one_mul]
    calc
      (L.sequence.parameters j).u*|coefficientTrace (X := PlanarState k alpha) (A.affinePart j)| ≤
          (L.sequence.parameters j).u*((1-alpha)*(L.sequence.parameters j).u) :=
        mul_le_mul_of_nonneg_left (A.affine_trace_abs_le j)
          (L.sequence.model j).positive.u_pos.le
      _ = _ := by ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa using (L.sequence.u_zero.pow 2).const_mul (1-alpha)

/-- Forget the separately supplied limiting column and retain only the
raw all-state first-variation estimate and full moving-receiver bound. -/
def sourceEstimate : SourceReceiverEstimate hk C L where
  sourceRow := A.sourceRow
  receiverState := A.receiverState
  Cbound := A.Cbound
  Cbound_pos := A.Cbound_pos
  receiver_bound := A.receiver_bound
  source_row_bound := A.source_row_bound

end RowAsymptotics

/-- Projection onto the complete anchored F polynomial. Its complement
retains all q,c,H coordinates; this is a decomposition, not a restriction
of the physical state space. -/
def characteristicPart (k : ℕ) (alpha : ℝ) : Module.End ℝ (PlanarState k alpha) where
  toFun x := (x.1,0,0,0)
  map_add' x y := by simp
  map_smul' a x := by simp

namespace SourceReceiverEstimate
variable {hk : 0 < k} {C : EndpointCalibration k}
  {L : PhysicalLimit (alpha := alpha) hk} (A : SourceReceiverEstimate hk C L)

/-- The source-row error vanishes on the actual moving receiver state.
The complete receiver bound is essential: a pointwise row estimate on
fixed states alone would not justify substituting this sequence. -/
theorem source_receiver_error_zero : Tendsto (fun j =>
    A.sourceRow j (A.receiverState j)+(1-alpha)*
      (L.sequence.model j).normalizedCap hk (A.receiverState j) (sourceState C alpha))
    atTop (𝓝 0) := by
  have hb (j : ℕ) : ‖A.sourceRow j (A.receiverState j)+(1-alpha)*
      (L.sequence.model j).normalizedCap hk (A.receiverState j) (sourceState C alpha)‖ ≤
      A.Cbound*Real.sqrt (L.sequence.parameters j).u*Real.sqrt A.Cbound := by
    rw [Real.norm_eq_abs]
    exact (A.source_row_bound j (A.receiverState j)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (A.receiver_bound j))
        (mul_nonneg A.Cbound_pos.le (Real.sqrt_nonneg _)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  have hs : Tendsto (fun j => Real.sqrt (L.sequence.parameters j).u) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using! Real.continuous_sqrt.continuousAt.tendsto.comp L.sequence.u_zero
  simpa using (hs.const_mul A.Cbound).mul_const (Real.sqrt A.Cbound)

/-- Once the actual normalized cap pairing on the bounded receiver has
its limit, the row-error estimate transfers that limit to the physical
source. This separates a finite-dimensional moving-column argument from
the raw source first variation; neither step is assumed to identify a
transfer eigenvector or a receiver-coordinate limit. -/
theorem source_receiver_limit_of_cap_pairing (b : ℝ)
    (hcap : Tendsto (fun j => (L.sequence.model j).normalizedCap hk
      (A.receiverState j) (sourceState C alpha)) atTop (𝓝 b)) :
    Tendsto (fun j => endpointSign k*A.sourceRow j (A.receiverState j)) atTop
      (𝓝 (-(1-alpha)*(endpointSign k*b))) := by
  have h := (A.source_receiver_error_zero.sub (hcap.const_mul (1-alpha))).const_mul
    (endpointSign k)
  convert h using 1
  · funext j
    ring
  · ring

theorem limiting_cap_pairing_from_observations
    (ha : 0 < alpha) (ha' : alpha < 2/3) (qbar : ℝ)
    (hF : ∀ a, Tendsto (fun j =>
      (polynomialEvalEquiv 1 k).symm (A.receiverState j).1.val a) atTop (𝓝 0))
    (hq : Tendsto (fun j => lineValue (A.receiverState j).2.1.val 0) atTop (𝓝 qbar)) :
    Tendsto (fun j => L.value.P (A.receiverState j) (sourceState C alpha)) atTop
      (𝓝 (qbar*mixedFunctional alpha (characteristicSource C alpha).val)) := by
  have hFstate : ∀ block a, Tendsto (fun j =>
      stateCoefficient (characteristicPart k alpha (A.receiverState j)) block a) atTop
      (𝓝 (stateCoefficient (0 : PlanarState k alpha) block a)) := by
    intro block a
    fin_cases block
    · simpa [characteristicPart, stateCoefficient] using hF a
    · simpa [characteristicPart, stateCoefficient] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · simpa [characteristicPart, stateCoefficient] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · simpa [characteristicPart, stateCoefficient] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hFpair := stateLinear_tendsto (L.value.P.flip (sourceState C alpha))
    (fun j => characteristicPart k alpha (A.receiverState j)) 0 hFstate
  have hsplit (j : ℕ) :
      L.value.P (A.receiverState j) (sourceState C alpha) =
        L.value.P (characteristicPart k alpha (A.receiverState j)) (sourceState C alpha)+
          lineValue (A.receiverState j).2.1.val 0*
            mixedFunctional alpha (characteristicSource C alpha).val := by
    have he : A.receiverState j = characteristicPart k alpha (A.receiverState j)+
        (0,(A.receiverState j).2.1,(A.receiverState j).2.2.1,(A.receiverState j).2.2.2) := by
      apply Prod.ext
      · exact (add_zero (A.receiverState j).1).symm
      · exact (zero_add (A.receiverState j).2).symm
    have hm := mixed_value_identity hk ha ha' C L.value
      (A.receiverState j).2.1 (A.receiverState j).2.2.1 (A.receiverState j).2.2.2
      (characteristicSource C alpha)
    conv_lhs => rw [he]
    rw [map_add, LinearMap.add_apply]
    change _+L.value.P (0,(A.receiverState j).2.1,
      (A.receiverState j).2.2.1,(A.receiverState j).2.2.2)
        ((characteristicSource C alpha),0,0,0) = _
    rw [hm]
  simp_rw [hsplit]
  simpa only [LinearMap.flip_apply, map_zero, LinearMap.zero_apply, zero_add] using
    hFpair.add (hq.mul_const (mixedFunctional alpha (characteristicSource C alpha).val))

/-- Coefficient convergence of the caps is uniform on this bounded
moving receiver column. The proof uses the complete finite state, and
requires no receiver subsequence and no pointwise-to-moving shortcut. -/
theorem actual_cap_pairing_from_observations
    (ha : 0 < alpha) (ha' : alpha < 2/3) (qbar : ℝ)
    (hF : ∀ a, Tendsto (fun j =>
      (polynomialEvalEquiv 1 k).symm (A.receiverState j).1.val a) atTop (𝓝 0))
    (hq : Tendsto (fun j => lineValue (A.receiverState j).2.1.val 0) atTop (𝓝 qbar)) :
    Tendsto (fun j => (L.sequence.model j).normalizedCap hk
      (A.receiverState j) (sourceState C alpha)) atTop
      (𝓝 (qbar*mixedFunctional alpha (characteristicSource C alpha).val)) := by
  have herror := stateAction_moving_difference_zero
    (fun j => (L.sequence.model j).normalizedCap hk) L.value.P A.receiverState
    (sourceState C alpha) A.Cbound A.receiver_bound
    (fun z => L.cap_converges z (sourceState C alpha))
  have hvalue := A.limiting_cap_pairing_from_observations ha ha' qbar hF hq
  convert herror.add hvalue using 1
  · funext j
    ring
  · ring

/-- The last source/receiver limit of RowAsymptotics is now derived from
its preceding raw estimate and the two stated observations. This can be
used before assembling that record, so it does not rely on its limit
field or assume convergence of a whole receiver vector. -/
theorem source_receiver_limit_from_observations
    (ha : 0 < alpha) (ha' : alpha < 2/3)
    (hF : ∀ a, Tendsto (fun j =>
      (polynomialEvalEquiv 1 k).symm (A.receiverState j).1.val a) atTop (𝓝 0))
    (hq : Tendsto (fun j => lineValue (A.receiverState j).2.1.val 0) atTop (𝓝 (1/3 : ℝ))) :
    Tendsto (fun j => endpointSign k*A.sourceRow j (A.receiverState j)) atTop
      (𝓝 (-(1-alpha)*(endpointSign k*
        mixedFunctional alpha (characteristicSource C alpha).val)/3)) := by
  have h := A.source_receiver_limit_of_cap_pairing
    ((1/3 : ℝ)*mixedFunctional alpha (characteristicSource C alpha).val)
    (A.actual_cap_pairing_from_observations ha ha' (1/3) hF hq)
  convert h using 1 <;> ring

end SourceReceiverEstimate

/-- Physical row existence is existential in the cofinal sequence: it may
refine the Bellman choices to pay the contact and finite-epsilon tolerances.
It does not incorrectly claim that every sequence with eta/u→0 has uniform
receiver constants or the required first-order remainder bound. -/
theorem physicalRows_exists (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (C : EndpointCalibration k) :
    ∃ L : PhysicalLimit (alpha := alpha) hk, Nonempty (RowAsymptotics hk C L) := by
  obtain ⟨strip⟩ := fullStripLift_exists k hk
  -- All windows precede this one physical constructor. Forgetting a
  -- stronger window preserves the actual source indices and models.
  obtain ⟨L,⟨W⟩⟩ := physicalLimit_exists_ordered k hk alpha ha ha' hgeometry
    (receiverRemainderTolerances hk strip alpha
      (sourceCutTolerances hk strip alpha (sourceReceiverObservationTolerances hk alpha)))
  let Ws := W.forgetReceiverRemainder hk strip
  let Wo := Ws.forgetSourceCut hk strip
  obtain ⟨S,hS,hsource⟩ := L.finiteReceiverCutRow_sqrt_bound strip Ws C
    (fun j => (Wo.bounds j).epsilon_tol.le)
  obtain ⟨E,Z,hE,hZ,henergy,hF,hcontact,hstate,hq⟩ :=
    L.sourceReceiver_observations_of_witness ha ha' Wo
  obtain ⟨D,hD,hbaseline⟩ := L.remainderBaseline_trace_bound strip W
  let B : ℝ := S+E+Z+D
  have hB : 0 < B := by dsimp [B]; linarith
  have hSB : S ≤ B := by dsimp [B]; linarith
  have hEB : E ≤ B := by dsimp [B]; linarith
  have hZB : Z ≤ B := by dsimp [B]; linarith
  have hDB : D ≤ B := by dsimp [B]; linarith
  let U := fun j => (L.sequence.model j).sourceReceiverField hk (W.fullSigns j)
  let z := fun j => (L.sequence.model j).sourceReceiverState hk (W.fullSigns j)
  let row := fun j => (L.sequence.model j).finiteReceiverCutRow hk
  have hz : ∀ j, stateSq (z j) ≤ B := fun j => (hstate j).trans hZB
  have hrow : ∀ j x,
      |row j x+(1-alpha)*(L.sequence.model j).normalizedCap hk x (sourceState C alpha)| ≤
        B*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x) := by
    intro j x
    exact (hsource j x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hSB (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  -- The limiting mixed column is derived from the already proved raw
  -- physical row, the full state bound and the two actual observations.
  let A : SourceReceiverEstimate hk C L :=
    { sourceRow := row
      receiverState := z
      Cbound := B
      Cbound_pos := hB
      receiver_bound := hz
      source_row_bound := hrow }
  refine ⟨L,⟨{
    receiverField := U
    receiverState := z
    receiverState_eq := fun _ => rfl
    sourceRow := row
    baseline := L.remainderBaseline W
    affinePart := fun j => (L.sequence.model j).satelliteAffineLeadingPart hk (W.fullSigns j)
    Cbound := B
    Cbound_pos := hB
    receiver_energy_bound := ?_
    receiver_bound := hz
    receiver_F_zero := hF
    receiver_q_zero := hq
    source_row_bound := hrow
    baseline_bound := fun j => (hbaseline j).trans hDB
    affine_trace := fun j => (L.sequence.model j).satelliteAffineLeadingPart_trace hk (W.fullSigns j)
    trace_identity := fun j => L.physicalTraceDefect_remainderBaseline W j
    source_receiver_limit := A.source_receiver_limit_from_observations ha ha' hF hq
  }⟩⟩
  intro j
  rw [receiverEnergy_eq_restriction]
  exact (henergy j).trans hEB

/-- The spectral sign is an exact consequence of the full produced rows. -/
theorem scaled_trace_defect_tendsto (hk : 0 < k) (C : EndpointCalibration k)
    (L : PhysicalLimit (alpha := alpha) hk) (A : RowAsymptotics hk C L) :
    Tendsto (fun j => (L.sequence.parameters j).u*
      physicalTraceDefect (L.sequence.model j) hk) atTop
      (𝓝 (-(1-alpha)*(endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val)/3)) := by
  have h := (A.baseline_decay.sub A.affine_decay).add A.source_receiver_limit
  convert h using 1
  · funext j
    rw [A.trace_identity]
    have hu : (L.sequence.parameters j).u ≠ 0 := ne_of_gt (L.sequence.model j).positive.u_pos
    field_simp [hu] <;> ring
  · simp

end RitzPk.Completion.Planar
