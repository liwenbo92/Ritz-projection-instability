import RitzPk.Completion.Inputs.OpenHostSeriesRegularity
import RitzPk.Completion.Inputs.OpenHostSeriesEnergy
import RitzPk.Completion.Inputs.Catalogue

/-!
# Constructing the actual common input from open-host primitive data

This is an analytic constructor, not a replacement statement for
I-CATALOGUE. The frozen geometric bank must still produce its hypotheses
and the selected stages must retain the same source and entire dual.
No finite-element degree occurs before the resulting input is built.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Distributions Topology BigOperators
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Actual H01 sum, chosen continuous representative, exact essential
unit norm, compact interior support, smoothness off one interior point,
and the requested energy bound are constructed together. The inputs are
individual test functions, support geometry, and numerical budgets. -/
def commonInputOfOpenHostSources (F : OpenHostSources Ω) (hd : 2 ≤ d)
    (a e : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hvanish : FiniteCoefficientSuperlevels a)
    (j₀ : ℕ) (hunit : a j₀ = 1)
    (he : Summable e) (he2 : Summable (fun j => (e j)^2))
    (henergy : ∀ j, ‖H01_gradient Ω (H01_test Ω (F.source j))‖ ≤ e j)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : (∑' j, (e j)^2) ≤ ε^2) :
    CommonInput Ω ε := by
  have habs : ∀ j, |a j| ≤ 1 := fun j => by
    rw [abs_of_nonneg (ha j).1]
    exact (ha j).2
  have hs := F.summable hd a e habs he henergy
  exact
    { u := F.input a
      value := F.value a
      representation := F.input_value_ae a hs
      nonnegative := fun x => (F.value_range a ha x).1
      continuous := F.value_continuous a hvanish
      unit := F.input_unit a hs ha j₀ hunit
      compact := F.commonCompact.of_isClosed_subset isClosed_closure (F.value_support a)
      inside := (F.value_support a).trans F.commonInside
      accumulation := F.accumulation
      accumulationInside := F.accumulationInside
      smoothOff := F.value_smooth_off a
      energy := F.input_gradient_le a e hs habs he2 henergy ε hε hbudget }

@[simp] theorem commonInputOfOpenHostSources_u (F : OpenHostSources Ω) (hd : 2 ≤ d)
    (a e : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hvanish : FiniteCoefficientSuperlevels a) (j₀ : ℕ) (hunit : a j₀ = 1)
    (he : Summable e) (he2 : Summable (fun j => (e j)^2))
    (henergy : ∀ j, ‖H01_gradient Ω (H01_test Ω (F.source j))‖ ≤ e j)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : (∑' j, (e j)^2) ≤ ε^2) :
    (commonInputOfOpenHostSources F hd a e ha hvanish j₀ hunit
      he he2 henergy ε hε hbudget).u = F.input a := rfl

end RitzPk.Completion.Inputs
