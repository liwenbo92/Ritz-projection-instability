import RitzPk.Completion.Core.FacetCanonicalInputs
import RitzPk.Completion.Public.ExactAffineInputs

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set

/-- Exact-domain strong instability after supplying one actual enclosed
seed and proving its actual analytic facet graph. This conditional theorem
does not add a graph assumption to the unconditional public G01 targets. -/
theorem G01_of_enclosedSeed_connectedFacets {m : ℕ} (hd : 2 ≤ m+1)
    (Ω : TopologicalSpace.Opens (E (m+1)))
    (hΩ : Bornology.IsBounded (Ω : Set (E (m+1))))
    (hne : (Ω : Set (E (m+1))).Nonempty) (initial : BoundaryFittedMesh Ω)
    (k : ℕ) (hk : 1 ≤ k) (S : EnclosedSeed (m+1) k)
    (hconn : ∀ i j : S.geometry.Cell,
      Relation.ReflTransGen (InteriorFacetLink S.geometry.frame S.geometry.cells) i j)
    (ell : ℝ) (hell : 0 < ell) : ExactAffineStrong Ω k hd ell := by
  obtain ⟨I⟩ := S.canonicalInputs_of_connected_facets (show 0 < k by omega) hd hconn
  exact G01_of_canonicalInputs hd Ω hΩ hne initial k hk S I ell hell

end RitzPk.Completion.Public
