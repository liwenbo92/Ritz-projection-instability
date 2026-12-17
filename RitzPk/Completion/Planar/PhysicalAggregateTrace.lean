import RitzPk.Completion.Planar.PhysicalAggregateFinite
import RitzPk.Completion.Planar.PhysicalLimit
import RitzPk.Completion.Planar.StateCoefficientModel

/-!
# Exact two-child aggregate and the bounded central trace component

This module expands the actual stationary aggregate at its actual full
minimizer. In dimension two the two physical weights equal one. Short
normalization is an exact similarity, so its trace is unchanged even
though its condition number need not be uniformly bounded.

The normalized aggregate is exactly id + epsilon times the complete
central-velocity map + endpointSign times the actual satellite map.
Actual full-control convergence bounds the central trace on the same
sequence, including its finite prefix. The satellite trace divided by
epsilon is retained verbatim. No source-cut/rank-one identification,
affine trace formula or divided satellite remainder bound is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

abbrev fullTraceBasis (X : Type*) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] :=
  Module.finBasis ℝ X

abbrev fullEndNegative {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A : Module.End ℝ X) : Module.End ℝ X := -A

theorem coefficientTrace_fullEndNegative {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (A : Module.End ℝ X) :
    coefficientTrace (fullEndNegative A) = -coefficientTrace A := coefficientTrace_neg A

private theorem centralTraceConvergence {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (T : ℕ → Module.End ℝ X)
    (h : ∀ x : X, ∀ g : Module.Dual ℝ X, ∃ a : ℝ,
      Tendsto (fun j => g (T j x)) atTop (𝓝 a)) :
    ∃ b : ℝ, Tendsto (fun j => coefficientTrace (fullEndNegative (T j))) atTop (𝓝 b) := by
  let e := Module.finBasis ℝ X
  have hentry (i : Fin (Module.finrank ℝ X)) := h (e i) (e.coord i)
  choose a ha using hentry
  refine ⟨-(∑ i, a i),?_⟩
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => ha i)
  simp only [coefficientTrace_fullEndNegative]
  simpa only [coefficientTrace_eq_basis_sum,e] using hsum.neg

theorem coefficientTrace_abs_bound_of_convergence
    (T : ℕ → Module.End ℝ (PlanarState k alpha))
    (h : ∃ b : ℝ, Tendsto (fun j => coefficientTrace (X := PlanarState k alpha) (T j)) atTop (𝓝 b)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j, |coefficientTrace (X := PlanarState k alpha) (T j)| ≤ B := by
  obtain ⟨b,hb⟩ := h
  exact realSequence_abs_bound_of_tendsto _ b hb

namespace PhysicalLimit
variable {hk : 0 < k} (L : PhysicalLimit (alpha := alpha) hk)

/-- The bounded central contribution only. A further satellite remainder
cannot be added to this baseline without its actual separate estimate. -/
def centralBaseline (j : ℕ) : Module.End ℝ (PlanarState k alpha) :=
  fullEndNegative (X := PlanarState k alpha) ((L.sequence.model j).normalizedMinimizerVelocityLinear hk)

/-- Full-control convergence provides scalar convergence of each fixed
basis diagonal and hence of the central trace, on the original sequence. -/
theorem centralBaseline_trace_converges :
    ∃ b : ℝ, Tendsto (fun j => coefficientTrace (X := PlanarState k alpha) (L.centralBaseline j)) atTop (𝓝 b) := by
  apply centralTraceConvergence (X := PlanarState k alpha)
    (fun j => (L.sequence.model j).normalizedMinimizerVelocityLinear hk)
  intro x g
  obtain ⟨v,_,hv,_⟩ := L.minimizing_controls x
  exact ⟨g v,stateLinear_tendsto g
    (fun j => (L.sequence.model j).normalizedMinimizerVelocityLinear hk x) v hv⟩

/-- An all-index bound, including the finite prefix, derived from actual
complete minimizing controls. It does not bound the satellite trace. -/
theorem centralBaseline_trace_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ j, |coefficientTrace (X := PlanarState k alpha) (L.centralBaseline j)| ≤ B := by
  exact coefficientTrace_abs_bound_of_convergence L.centralBaseline L.centralBaseline_trace_converges

theorem physicalTraceDefect_central_satellite (j : ℕ) :
    physicalTraceDefect (L.sequence.model j) hk=
      coefficientTrace (X := PlanarState k alpha) (L.centralBaseline j)-
        (endpointSign k/(L.sequence.parameters j).epsilon)*
          coefficientTrace (X := PlanarState k alpha) ((L.sequence.model j).normalizedSatelliteTransfer hk) := by
  simpa only [centralBaseline,coefficientTrace_fullEndNegative] using
    (L.sequence.model j).physicalTraceDefect_two_child hk

end PhysicalLimit
end RitzPk.Completion.Planar
