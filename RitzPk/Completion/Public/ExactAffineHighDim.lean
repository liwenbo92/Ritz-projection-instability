import RitzPk.Completion.Public.ExactAffineBase
import RitzPk.Completion.HighDim.Spectral

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ}

theorem G01_highDim (hd : 3 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (initial : BoundaryFittedMesh Ω)
    (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) (hell : 0 < ell) :
    ExactAffineStrong Ω k (by omega) ell := by
  obtain ⟨S⟩ := HighDim.enclosedSeedExists d k hd hk
  exact G01_of_enclosedSeed (by omega) Ω hΩ hne initial k hk S ell hell

end RitzPk.Completion.Public
