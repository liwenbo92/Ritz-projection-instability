import RitzPk.Completion.Core.CanonicalProduction
import RitzPk.Completion.Public.ExactAffineInputs

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ}

/-- Assemble the exact physical theorem after receiving one actual seed.
The structural constants and compact source support precede grading.
No H10/HPOS, metric perturbation, nesting, convexity or simple-connectivity
premise is introduced. The remaining physical construction leaves stay
visible through the invoked common producers. -/
theorem G01_of_enclosedSeed (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (initial : BoundaryFittedMesh Ω)
    (k : ℕ) (hk : 1 ≤ k) (S : EnclosedSeed d k)
    (ell : ℝ) (hell : 0 < ell) : ExactAffineStrong Ω k hd ell := by
  obtain ⟨I⟩ := S.canonicalInputs (show 0 < k by omega) hd
  exact G01_of_canonicalInputs hd Ω hΩ hne initial k hk S I ell hell

end RitzPk.Completion.Public
