import RitzPk.PositiveScheduled
import RitzPk.Completion.Public.SuppliedSchedules

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory PositiveTests
open scoped Classical ENNReal Topology Distributions
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {C : StructuralConstants d Ω}
  {hd : 2 ≤ d} {ell Λ ν : ℝ}

def ScheduledFamily.Positive (F : ScheduledFamily Ω k hd C) : Prop :=
  ∀ j x, 0 ≤ F.source j x

end RitzPk.Completion.Public
