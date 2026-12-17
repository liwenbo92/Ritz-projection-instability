import RitzPk.Completion.Geometry.SupportedPositiveLift

/-!
# Unchanged complete HPOS data interface

The original PaddedHostData declaration is moved here verbatim solely
so its concrete padding producer can sit below HostTransport without a
circular import. All fields and the fully qualified name are retained.
The signed and padded existence theorem headers remain in HostTransport;
no new producer premise or accepted theorem is introduced by this move.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped ENNReal Distributions BigOperators
variable {d : ℕ}

/-- A padded output is stronger than a signed H10 output. Both complete
supports are inside a legal compact relative core, and the actual cutoff
gradient vanishes there. A zero boundary trace alone gives none of this. -/
structure PaddedHostData (H : NormalizedHost d) (k : ℕ)
    (h s c C κref κphys : ℝ) where
  signed : HostCompletion H k h s c C κref κphys
  core : Set (E d)
  coreCompact : IsCompact core
  coreInside : core ⊆ (H.U : Set (E d))
  outerSupport : Set (E d)
  outerCompact : IsCompact outerSupport
  outerInside : outerSupport ⊆ (H.U : Set (E d))
  sourceCore : tsupport (signed.w : E d → ℝ) ⊆ core
  dualCore : SupportedDual H.U signed.z.val core
  cutoff : TestFunction H.U ℝ ⊤
  cutoffRange : ∀ x, 0 ≤ cutoff x ∧ cutoff x ≤ 1
  cutoffOne : ∀ x ∈ core, cutoff x = 1
  sourceOuter : tsupport (signed.w : E d → ℝ) ⊆ outerSupport
  cutoffOuter : tsupport (cutoff : E d → ℝ) ⊆ outerSupport
  cutoffFlat : ∀ᵐ x ∂volume, x ∈ core → H01_gradient H.U (H01_test H.U cutoff) x = 0
  cutoffEnergy : ‖H01_gradient H.U (H01_test H.U cutoff)‖ ≤ C * s / h
  sourceBound : ∀ x, |signed.w x| ≤ 1
  σ : ℝ
  signUnit : |σ| = 1
  signedPeak : ∃ x, σ * signed.w x = 1

end RitzPk.Completion.Geometry
