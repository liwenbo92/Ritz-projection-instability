import RitzPk.Completion.Public.ExactAffinePlanar
import RitzPk.Completion.Public.ExactAffineHighDim

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ}

theorem G01 (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (initial : BoundaryFittedMesh Ω)
    (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) (hell : 0 < ell) :
    ExactAffineStrong Ω k hd ell := by
  by_cases h : d = 2
  · subst d
    exact G01_planar Ω hΩ hne initial k hk ell hell
  · exact G01_highDim (by omega) Ω hΩ hne initial k hk ell hell

end RitzPk.Completion.Public
