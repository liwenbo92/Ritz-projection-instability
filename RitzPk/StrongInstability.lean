import RitzPk.Completion.Public.ExactAffine
import RitzPk.Completion.Public.ExactAffineExplicit
import RitzPk.Completion.Public.BackgroundSeed
import RitzPk.Completion.Core.AllDegree

/-!
# Strong instability of the full Dirichlet Ritz projection

The exact-domain conclusion is expanded in RitzPk.ExplicitAffineStrong.
It uses actual boundary-fitted affine meshes, smooth nonnegative inputs
of unit essential supremum, and the projection RitzPk.meshRitz.
The imported theorems RitzPk.Completion.Public.G20 and G21 give the
corresponding background and one-sided C² domain assertions. Their
stage domains and ambient operators are retained separately.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set

/-- Every fixed degree at least one in every dimension at least two.
A single family for each grading request works for every real log power.
On this family the full projections still converge on fixed H01 inputs. -/
theorem strongInstability {d : ℕ} (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (initial : BoundaryFittedMesh Ω)
    (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) (hell : 0 < ell) :
    ExplicitAffineStrong hd Ω hΩ k ell :=
  explicitAffineStrong_of_G01 hd Ω hΩ k ell
    (Completion.Public.G01 hd Ω hΩ hne initial k hk ell hell)

end RitzPk
