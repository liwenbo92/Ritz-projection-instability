import RitzPk.Completion.Planar.VelocityVariationalLower

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

theorem physicalAsymptotics_constructed_ordered (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) (T : OrderedPhysicalTolerances) :
    ∃ C : PreparedPhysicalCaps (alpha := alpha) hk, Nonempty (PhysicalAsymptotics hk C.sequence) ∧
      Nonempty (OrderedPhysicalWitness T C.sequence) := by
  obtain ⟨C,P,K,hPs,hP,hPV,hcap,hcontrols,hK,hchar,hpay,hcontact,hlower,hrecovery,hordered⟩ :=
    physicalCapPreparation_control_recovery_exists_ordered hk ha ha' hgeometry strip T
  refine ⟨C,⟨{
    P := P
    cap_converges := hcap
    minimizing_controls := hcontrols
    characteristicConstant := K
    characteristicConstant_pos := fun j => lt_of_lt_of_le zero_lt_one (hK j)
    receiverConstant := 1
    receiverConstant_pos := zero_lt_one
    characteristic_bound := ?_
    characteristic_tolerance := ?_
    contact_bias_paid_early := ?_
    lower := ?_
    recovery := hrecovery }⟩,hordered⟩
  · intro j x
    simpa only [one_mul] using hchar j x
  · intro j
    simpa only [one_mul,physicalSequenceScale] using hpay j
  · intro j t ht
    simpa only [physicalSequenceScale] using hcontact j t ht
  · intro x U v L hroot hvelocity hresidual hlegal
    exact physicalSequence_variational_lower hk C.sequence P hcap hlower x U v L
      hroot hvelocity hresidual hlegal

/-- The historical asymptotics producer forgets only the retained
ordered-budget witness. Every original field is the same actual field. -/
theorem physicalAsymptotics_constructed (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) :
    ∃ C : PreparedPhysicalCaps (alpha := alpha) hk, Nonempty (PhysicalAsymptotics hk C.sequence) := by
  obtain ⟨C,hC,_⟩ :=
    physicalAsymptotics_constructed_ordered k hk alpha ha ha' hgeometry strip
      OrderedPhysicalTolerances.unit
  exact ⟨C,hC⟩

/-- The exact historical existence statement is obtained without
changing its quantifier order: choose the already constructed family
and the identity subsequence. -/
theorem physicalAsymptotics_constructed_original_statement (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) :
    ∃ C : PreparedPhysicalCaps (alpha := alpha) hk,
      ∃ sigma : ℕ → ℕ, ∃ hsigma : StrictMono sigma,
        Nonempty (PhysicalAsymptotics hk (C.sequence.reindex sigma hsigma.tendsto_atTop)) := by
  obtain ⟨C,hC⟩ := physicalAsymptotics_constructed k hk alpha ha ha' hgeometry strip
  refine ⟨C,id,strictMono_id,?_⟩
  change Nonempty (PhysicalAsymptotics hk C.sequence)
  exact hC

end RitzPk.Completion.Planar
