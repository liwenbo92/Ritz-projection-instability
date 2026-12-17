import RitzPk.Completion.Public.ExactAffineFacets
import RitzPk.Completion.Planar.All

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set

theorem G01_planar (Ω : TopologicalSpace.Opens (E 2))
    (hΩ : Bornology.IsBounded (Ω : Set (E 2)))
    (hne : (Ω : Set (E 2)).Nonempty) (initial : BoundaryFittedMesh Ω)
    (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) (hell : 0 < ell) :
    ExactAffineStrong Ω k (by decide) ell := by
  obtain ⟨S, hconn⟩ := Planar.enclosedSeedWithFacetsExists k hk
  exact G01_of_enclosedSeed_connectedFacets (m := 1) (by decide)
    Ω hΩ hne initial k hk S hconn ell hell

end RitzPk.Completion.Public
