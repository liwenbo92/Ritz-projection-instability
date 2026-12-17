import RitzPk.Completion.Planar.PhysicalAggregateTrace
import RitzPk.Completion.Planar.ReceiverRemainderBounds
import RitzPk.Completion.Planar.PhysicalControlSizeBounds
import RitzPk.Completion.Planar.ReceiverObservationSequence

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

def receiverRemainderRadius (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta zeta : ℝ) : ℝ :=
  if hu : 0 < u then
    (satelliteCornerRemainder_divided_final_threshold (alpha := alpha)
      hk strip u eta zeta (u^2) (sq_pos_of_pos hu)).choose
  else 1

theorem receiverRemainderRadius_pos (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta zeta : ℝ) : 0 < receiverRemainderRadius hk strip alpha u eta zeta := by
  unfold receiverRemainderRadius
  split_ifs with hu
  · exact (satelliteCornerRemainder_divided_final_threshold (alpha := alpha)
      hk strip u eta zeta (u^2) (sq_pos_of_pos hu)).choose_spec.1
  · exact zero_lt_one

theorem receiverRemainderRadius_spec (hk : 0 < k) (strip : FullStripLift k)
    (p : Parameters) (R : PhysicalModel alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (he : p.epsilon ≤ 1/4)
    (heps : p.epsilon < receiverRemainderRadius hk strip alpha p.u p.eta p.zeta)
    (x : PlanarState k alpha) :
    stateSq (p.epsilon⁻¹ • R.satelliteCornerRemainder hk hsg x) ≤
      p.u^2*R.normalizedCurrentControlSize hk x := by
  unfold receiverRemainderRadius at heps
  rw [dif_pos R.positive.u_pos] at heps
  exact (satelliteCornerRemainder_divided_final_threshold (alpha := alpha)
    hk strip p.u p.eta p.zeta (p.u^2) (sq_pos_of_pos R.positive.u_pos)).choose_spec.2.2 p R hsg rfl rfl rfl heps he x

/-- Preserve any existing budget, including nonmonotone source-index
dependence. Only the last width is further restricted. -/
def receiverRemainderTolerances (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (T : OrderedPhysicalTolerances) : OrderedPhysicalTolerances where
  uTol := T.uTol
  uTol_pos := T.uTol_pos
  etaTol := T.etaTol
  etaTol_pos := T.etaTol_pos
  zetaTol := T.zetaTol
  zetaTol_pos := T.zetaTol_pos
  epsilonTol := fun j u eta zeta => min (T.epsilonTol j u eta zeta)
    (receiverRemainderRadius hk strip alpha u eta zeta)
  epsilonTol_pos := fun j u eta zeta hu heta hzeta =>
    lt_min (T.epsilonTol_pos j u eta zeta hu heta hzeta)
      (receiverRemainderRadius_pos hk strip alpha u eta zeta)

def OrderedPhysicalWitness.forgetReceiverRemainder (hk : 0 < k) (strip : FullStripLift k)
    {T : OrderedPhysicalTolerances} {Q : PhysicalSequence alpha}
    (W : OrderedPhysicalWitness (receiverRemainderTolerances hk strip alpha T) Q) :
    OrderedPhysicalWitness T Q where
  sourceIndex := W.sourceIndex
  sourceIndex_strict := W.sourceIndex_strict
  fullSigns := W.fullSigns
  epsilon_quarter := W.epsilon_quarter
  bounds := by
    intro j
    have h := W.bounds j
    exact ⟨h.u_tol,h.eta_tol,h.zeta_tol,h.epsilon_tol.trans_le (min_le_left _ _),
      h.u_scale,h.eta_ratio_scale,h.zeta_scale,h.epsilon_scale⟩

/-- Every complete coefficient tends to zero if the original full
coefficient square does. The constrained coefficient generators are not
treated as an independent basis. -/
theorem stateConverges_zero_of_stateSq (x : ℕ → PlanarState k alpha)
    (hx : Tendsto (fun j => stateSq (x j)) atTop (𝓝 0)) :
    StateConverges x 0 := by
  intro block a
  have hs : Tendsto (fun j => Real.sqrt (stateSq (x j))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using! (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hx
  have hz : Tendsto (fun j => stateCoefficient (x j) block a) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [neg_zero] using hs.neg) hs
      (fun j => (abs_le.mp (stateCoefficient_abs_le (x j) (block,a))).1)
      (fun j => (abs_le.mp (stateCoefficient_abs_le (x j) (block,a))).2)
  have hzero : stateCoefficient (0 : PlanarState k alpha) block a=0 :=
    congrFun (map_zero (stateCoefficientMap k alpha)) (block,a)
  simpa only [hzero] using hz

namespace PhysicalLimit
variable {hk : 0 < k} (L : PhysicalLimit (alpha := alpha) hk)

/-- The original actual remainder with its actual division, as a full
endomorphism. No limit map or pointwise replacement is used. -/
def dividedSatelliteRemainder {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness T L.sequence) (j : ℕ) : Module.End ℝ (PlanarState k alpha) :=
  (L.sequence.parameters j).epsilon⁻¹ •
    (L.sequence.model j).satelliteCornerRemainder hk (W.fullSigns j)

theorem dividedSatelliteRemainder_uniform_sq_bound (strip : FullStripLift k)
    {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness (receiverRemainderTolerances hk strip alpha T) L.sequence) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j x,
      stateSq (L.dividedSatelliteRemainder W j x) ≤
        B*(L.sequence.parameters j).u^2*stateSq x := by
  obtain ⟨B,hB,hsize⟩ := L.normalizedCurrentControlSize_uniform_bound
  refine ⟨B,hB,?_⟩
  intro j x
  have hwidth := (W.bounds j).epsilon_tol.trans_le (min_le_right _ _)
  have h := receiverRemainderRadius_spec hk strip (L.sequence.parameters j) (L.sequence.model j)
    (W.fullSigns j) (W.epsilon_quarter j) hwidth x
  have hpay := mul_le_mul_of_nonneg_left (hsize j x) (sq_nonneg (L.sequence.parameters j).u)
  exact h.trans (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hpay)

/-- The same actual divided full-state map tends coefficientwise to
zero. The constant follows the original PhysicalLimit, while the width
was selected earlier from geometry alone. -/
theorem dividedSatelliteRemainder_state_zero (strip : FullStripLift k)
    {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness (receiverRemainderTolerances hk strip alpha T) L.sequence)
    (x : PlanarState k alpha) :
    StateConverges (fun j => L.dividedSatelliteRemainder W j x) 0 := by
  obtain ⟨B,hB,hbound⟩ := L.dividedSatelliteRemainder_uniform_sq_bound strip W
  apply stateConverges_zero_of_stateSq
  apply squeeze_zero (fun j => stateSq_nonneg _) (fun j => hbound j x)
  simpa only [zero_pow (by norm_num : (2 : ℕ)≠0),mul_zero,zero_mul] using
    ((L.sequence.u_zero.pow 2).const_mul B).mul_const (stateSq x)

private theorem trace_zero_of_entries {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (T : ℕ → Module.End ℝ X)
    (h : ∀ (x : X) (f : Module.Dual ℝ X), Tendsto (fun j => f (T j x)) atTop (𝓝 (f 0))) :
    Tendsto (fun j => coefficientTrace (X := X) (T j)) atTop (𝓝 0) := by
  let b := Module.finBasis ℝ X
  have hentry (i : Fin (Module.finrank ℝ X)) := h (b i) (b.coord i)
  simp only [map_zero] at hentry
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hentry i)
  simpa only [coefficientTrace_eq_basis_sum,b,Finset.sum_const_zero] using hsum

-- Trace convergence uses only the diagonal formula. Do not reduce the chosen basis.
attribute [local irreducible] coefficientTrace

private theorem zeroTraceOfStateConverges
    (T : ℕ → Module.End ℝ (PlanarState k alpha))
    (hT : ∀ x, StateConverges (fun j => T j x) 0) :
    Tendsto (fun j => coefficientTrace (X := PlanarState k alpha) (T j)) atTop (𝓝 0) := by
  exact trace_zero_of_entries (X := PlanarState k alpha) T
    (fun x f => stateLinear_tendsto f (fun j => T j x) 0 (hT x))

/-- This is the complete basis trace of the actual divided remainder;
all higher-degree receiver modes were controlled before this trace. -/
theorem dividedSatelliteRemainder_trace_zero (strip : FullStripLift k)
    {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness (receiverRemainderTolerances hk strip alpha T) L.sequence) :
    Tendsto (fun j => coefficientTrace (X := PlanarState k alpha) (L.dividedSatelliteRemainder W j)) atTop (𝓝 0) := by
  exact zeroTraceOfStateConverges (L.dividedSatelliteRemainder W)
    (L.dividedSatelliteRemainder_state_zero strip W)

theorem dividedSatelliteRemainder_trace_bound (strip : FullStripLift k)
    {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness (receiverRemainderTolerances hk strip alpha T) L.sequence) :
    ∃ B : ℝ, 0 < B ∧ ∀ j, |coefficientTrace (X := PlanarState k alpha) (L.dividedSatelliteRemainder W j)| ≤ B :=
  coefficientTrace_abs_bound_of_convergence (L.dividedSatelliteRemainder W)
    ⟨0,L.dividedSatelliteRemainder_trace_zero strip W⟩

def remainderBaseline {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness T L.sequence) (j : ℕ) : Module.End ℝ (PlanarState k alpha) :=
  L.centralBaseline j+(-endpointSign k) • L.dividedSatelliteRemainder W j

theorem remainderBaseline_trace_bound (strip : FullStripLift k)
    {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness (receiverRemainderTolerances hk strip alpha T) L.sequence) :
    ∃ B : ℝ, 0 < B ∧ ∀ j, |coefficientTrace (X := PlanarState k alpha) (L.remainderBaseline W j)| ≤ B := by
  obtain ⟨C,hC,hcentral⟩ := L.centralBaseline_trace_bound
  obtain ⟨D,hD,hremainder⟩ := L.dividedSatelliteRemainder_trace_bound strip W
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro j
  rw [remainderBaseline,coefficientTrace_add,coefficientTrace_smul,neg_mul]
  calc
    _ ≤ |coefficientTrace (X := PlanarState k alpha) (L.centralBaseline j)|+
        |-(endpointSign k*coefficientTrace (X := PlanarState k alpha) (L.dividedSatelliteRemainder W j))| :=
      abs_add_le _ _
    _ = |coefficientTrace (X := PlanarState k alpha) (L.centralBaseline j)|+
        |coefficientTrace (X := PlanarState k alpha) (L.dividedSatelliteRemainder W j)| := by
      rw [abs_neg,abs_mul,endpointSign_abs,one_mul]
    _ ≤ C+D := add_le_add (hcentral j) (hremainder j)

/-- Exact source-cut identity with the now justified complete baseline.
The actual finite cut row remains visible and has not been identified
with the separate variational source row. -/
theorem physicalTraceDefect_remainderBaseline {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness T L.sequence) (j : ℕ) :
    physicalTraceDefect (L.sequence.model j) hk=
      coefficientTrace (X := PlanarState k alpha) (L.remainderBaseline W j)-endpointSign k*
        coefficientTrace (X := PlanarState k alpha) ((L.sequence.parameters j).epsilon⁻¹ •
          (L.sequence.model j).satelliteAffineBoundaryPart hk (W.fullSigns j))+
      (endpointSign k/(L.sequence.parameters j).u)*
        (L.sequence.model j).finiteReceiverCutRow hk
          ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)) := by
  rw [(L.sequence.model j).physicalTraceDefect_source_split hk (W.fullSigns j)]
  simp only [remainderBaseline,centralBaseline,dividedSatelliteRemainder,
    sub_eq_add_neg,coefficientTrace_add,coefficientTrace_fullEndNegative,coefficientTrace_smul,
    div_eq_mul_inv]
  ring

/-- Observations of the SAME actual receiver for any family carrying
the original observation budgets. This exposes the already proved
individual producers for stronger ordered constructors. -/
theorem sourceReceiver_observations_of_witness (ha : 0 < alpha) (ha' : alpha < 2/3)
    (W : OrderedPhysicalWitness (sourceReceiverObservationTolerances hk alpha) L.sequence) :
    ∃ E Z : ℝ, 0 < E ∧ 0 < Z ∧
      (∀ j, (L.sequence.parameters j).u*matchedEnergy
          ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
          ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))+
        (L.sequence.model j).normalizedCap hk
          ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j))
          ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)) ≤ E) ∧
      (∀ a : Exponent 1 k, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm
        ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)).1.val a) atTop (𝓝 0)) ∧
      (∀ a : Exponent 1 k, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm
        (receiverContactPolynomial k alpha ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j))) a)
        atTop (𝓝 ((polynomialEvalEquiv 1 k).symm (receiverLimitContact hk) a))) ∧
      (∀ j, stateSq ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)) ≤ Z) ∧
      Tendsto (fun j => lineValue ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)).2.1.val 0)
        atTop (𝓝 (1/3 : ℝ)) := by
  let Wc := W.observationCharacteristicWitness hk
  obtain ⟨E,hE,henergy⟩ := L.sourceReceiver_uniform_normalized_energy (Wc.characteristicEnergyWitness hk)
  let z := fun j => (L.sequence.model j).sourceReceiverState hk (W.fullSigns j)
  have hbare (j : ℕ) : (L.sequence.parameters j).u*matchedEnergy
      ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
      ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) ≤ E :=
    (le_add_of_nonneg_right ((L.sequence.model j).normalizedCap_nonnegative hk (z j))).trans (henergy j)
  have hcap (j : ℕ) : (L.sequence.model j).normalizedCap hk (z j) (z j) ≤ E :=
    (le_add_of_nonneg_left (mul_nonneg (L.sequence.model j).positive.u_pos.le
      (matchedEnergy_self_nonneg ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))))).trans (henergy j)
  have hF := L.sourceReceiver_characteristic_coefficients_zero Wc E hbare
  have hV := L.sourceReceiver_contact_coefficients_limit W E hbare
  obtain ⟨O,hO,hObound⟩ := receiverObservationSq_bound hk z hF hV
  obtain ⟨Z,hZ,hZbound⟩ := L.receiver_full_state_bound ha ha' z E O hcap hObound
  exact ⟨E,Z,hE,hZ,henergy,hF,hV,hZbound,receiver_q_zero_of_observations hk z hF hV⟩

end PhysicalLimit

/-- Construct one actual physical family carrying the original complete
receiver observations AND the stronger divided full-state remainder.
The displayed source estimate is still the actual variational row. -/
theorem physicalLimit_quantitative_source_receiver_remainder_exists
    (k : ℕ) (hk : 0 < k) (alpha : ℝ) (ha : 0 < alpha) (ha' : alpha < 2/3)
    (hgeometry : GeometryCenter alpha) (strip : FullStripLift k) (C : EndpointCalibration k) :
    ∃ L : PhysicalLimit (alpha := alpha) hk,
    ∃ W : OrderedPhysicalWitness (receiverRemainderTolerances hk strip alpha
      (sourceReceiverObservationTolerances hk alpha)) L.sequence,
    ∃ B E Z Q : ℝ, 0 < B ∧ 0 < E ∧ 0 < Z ∧ 1 ≤ Q ∧
      (∀ j x, |L.sourceVariationalRow strip W.epsilon_quarter W.fullSigns C j x+
        (1-alpha)*(L.sequence.model j).normalizedCap hk x (sourceState C alpha)| ≤
          B*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x)) ∧
      (∀ j, (L.sequence.parameters j).u*matchedEnergy
          ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
          ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))+
        (L.sequence.model j).normalizedCap hk
          ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j))
          ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)) ≤ E) ∧
      (∀ a : Exponent 1 k, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm
        ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)).1.val a) atTop (𝓝 0)) ∧
      (∀ a : Exponent 1 k, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm
        (receiverContactPolynomial k alpha ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j))) a)
        atTop (𝓝 ((polynomialEvalEquiv 1 k).symm (receiverLimitContact hk) a))) ∧
      (∀ j, stateSq ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)) ≤ Z) ∧
      Tendsto (fun j => lineValue ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)).2.1.val 0)
        atTop (𝓝 (1/3 : ℝ)) ∧
      (∀ j x, stateSq (L.dividedSatelliteRemainder W j x) ≤
        Q*(L.sequence.parameters j).u^2*stateSq x) ∧
      Tendsto (fun j => coefficientTrace (X := PlanarState k alpha) (L.dividedSatelliteRemainder W j)) atTop (𝓝 0) := by
  obtain ⟨L,⟨W⟩⟩ := physicalLimit_exists_ordered k hk alpha ha ha' hgeometry
    (receiverRemainderTolerances hk strip alpha (sourceReceiverObservationTolerances hk alpha))
  let Wo := W.forgetReceiverRemainder hk strip
  obtain ⟨B,hB,hsource⟩ := L.sourceVariationalRow_sqrt_bound strip W.epsilon_quarter W.fullSigns C
    (fun j => (Wo.bounds j).epsilon_tol.le)
  obtain ⟨E,Z,hE,hZ,henergy,hF,hV,hZbound,hq⟩ :=
    L.sourceReceiver_observations_of_witness ha ha' Wo
  obtain ⟨Q,hQ,hremainder⟩ := L.dividedSatelliteRemainder_uniform_sq_bound strip W
  exact ⟨L,W,B,E,Z,Q,hB,hE,hZ,hQ,hsource,henergy,hF,hV,hZbound,hq,hremainder,
    L.dividedSatelliteRemainder_trace_zero strip W⟩

end RitzPk.Completion.Planar
