import RitzPk.Completion.Planar.PhysicalLimit
import RitzPk.Completion.Planar.PhysicalAsymptoticsConstruction

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- Select the physical schedule and its strict supersolution jointly with
the control and Taylor-error budgets, then pass to an actual subsequence.

This is intentionally existential in the prepared family: u→0 and
eta/u→0 for an arbitrary prepared sequence do not force constants depending
on u to be paid, and do not force fixed-parameter Taylor remainders to vanish.
Only after choosing the required schedule may `PreparedPhysicalCaps.cap_le`
be used for compactness. -/
theorem physicalAsymptotics_exists (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) :
    ∃ C : PreparedPhysicalCaps (alpha := alpha) hk,
      ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ,
        Nonempty (PhysicalAsymptotics hk (C.sequence.reindex σ hσ.tendsto_atTop)) := by
  exact physicalAsymptotics_constructed_original_statement k hk alpha ha ha' hgeometry strip

theorem physicalValueVerification_exists (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (sequence : PhysicalSequence alpha) (D : PhysicalAsymptotics hk sequence) :
    ∃ V : FullBellmanValue (alpha := alpha) hk, V.P = D.P := by
  let equation := D.attainedEquation hk
  let positive := (sequence.model 0).positive
  refine ⟨equation.stableValue hk positive.alpha_pos positive.alpha_lt,?_⟩
  rfl

/-- Existence and attainment precede all algebraic identification of the
limit. No bare PSD solution of a Bellman equation is used as a replacement. -/
theorem physicalLimit_exists_ordered (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (T : OrderedPhysicalTolerances) :
    ∃ L : PhysicalLimit (alpha := alpha) hk,
      Nonempty (OrderedPhysicalWitness T L.sequence) := by
  obtain ⟨strip⟩ := fullStripLift_exists k hk
  obtain ⟨C,⟨D⟩,hordered⟩ :=
    physicalAsymptotics_constructed_ordered k hk alpha ha ha' hgeometry strip T
  let sequence := C.sequence
  obtain ⟨V, hV⟩ := physicalValueVerification_exists k hk alpha sequence D
  refine ⟨{
    sequence := sequence
    value := V
    cap_converges := ?_
    minimizing_controls := ?_
    characteristicConstant := D.characteristicConstant
    characteristicConstant_pos := D.characteristicConstant_pos
    receiverConstant := D.receiverConstant
    receiverConstant_pos := D.receiverConstant_pos
    characteristic_bound := D.characteristic_bound
    characteristic_tolerance := D.characteristic_tolerance
    contact_bias_paid_early := D.contact_bias_paid_early
    full_mismatch_zero := D.full_mismatch_zero hk
    lower := ?_
    recovery := ?_ },hordered⟩
  · simpa only [hV] using D.cap_converges
  · simpa only [hV] using D.attained_minimizing_controls hk
  · simpa only [hV] using D.lower
  · simpa only [hV] using D.recovery

/-- Original public limit existence, with its exact unchanged record.
The stronger constructor retains FullSigns, the quarter bound and all
ordered budgets on the same actual limit sequence for row consumers. -/
theorem physicalLimit_exists (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha) :
    Nonempty (PhysicalLimit (alpha := alpha) hk) := by
  obtain ⟨L,_⟩ := physicalLimit_exists_ordered k hk alpha ha ha' hgeometry
    OrderedPhysicalTolerances.unit
  exact ⟨L⟩

end RitzPk.Completion.Planar
