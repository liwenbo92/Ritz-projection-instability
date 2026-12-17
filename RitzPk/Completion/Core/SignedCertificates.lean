import RitzPk.Completion.Core.PhysicalFamilies

/-! A signed certificate is kept distinct from a positive certificate.
The common reaction-to-Ritz argument uses the same actual dual and every
test in the complete trial space, so it applies to either source sign. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal Distributions

variable {d : ℕ}

structure SignedStageCertificate (T : TrialStage d) (K : Set (E d)) (signal reaction : ℝ) where
  input : TestFunction T.D ℝ ⊤
  support : tsupport (input : E d → ℝ) ⊆ K
  unit : eLpNorm (input : E d → ℝ) ∞ (volume.restrict (T.D : Set (E d))) = 1
  dual : T.V
  signal_bound : signal ≤ |H01_dirichlet T.D (H01_test T.D input) dual|
  allProbe : ∀ v : T.V,
    |H01_dirichlet T.D v dual| ≤ reaction*(physicalEssentialSup T.D v).toReal

namespace SignedStageCertificate
variable {T : TrialStage d} {K : Set (E d)} {s C : ℝ}

def output (P : SignedStageCertificate T K s C) (hd : 2 ≤ d) : ℝ≥0∞ :=
  physicalEssentialSup T.D (T.ritz hd (H01_test T.D P.input))

theorem output_bound (P : SignedStageCertificate T K s C) (hd : 2 ≤ d) (hC : 0 < C) :
    P.output hd ≠ ⊤ ∧ s/C ≤ (P.output hd).toReal :=
  reaction_lower_bound T.D T.V (T.ritz hd) (T.ritz_mem hd) (T.ritz_variational hd)
    T.supFinite P.dual hC P.allProbe _ P.signal_bound

def ofPositive (P : PositiveStageCertificate T K s C) : SignedStageCertificate T K s C where
  input := P.input
  support := P.support
  unit := P.unit
  dual := P.dual
  signal_bound := P.signal_bound
  allProbe := P.allProbe

end SignedStageCertificate
end RitzPk.Completion
