import RitzPk.Completion.Public.FlowContracts
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev Set
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Allow for height overshoot while remaining inside the original flow tube. -/
def wider (P : FixedFlowHeight Ω) : FixedFlowHeight Ω :=
  { P with
    upper := (P.upper + P.R)/2
    lower_upper := by linarith [P.lower_upper,P.upper_R]
    upper_R := by linarith [P.upper_R]
    heightRange := fun p hp => ⟨(P.heightRange p hp).1,by
      linarith [(P.heightRange p hp).2,P.upper_R]⟩ }

end RitzPk.Completion.Public.QualitativeFlow
