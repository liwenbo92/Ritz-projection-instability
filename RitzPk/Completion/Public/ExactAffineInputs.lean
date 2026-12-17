import RitzPk.Completion.Core.AffineConstructionInputs
import RitzPk.Completion.Geometry.Approximation

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set
variable {d : ℕ}

def ExactAffineStrong (Ω : TopologicalSpace.Opens (E d)) (k : ℕ)
    (hd : 2 ≤ d) (ell : ℝ) : Prop :=
  StrongTheorem Ω k hd .nonnegative ell (fun _ _ _ F =>
    F.Exact ∧ F.Affine ∧ F.H01Approximation ∧ F.GradientConverges ∧ F.H01Converges)

/-- Independent consumer of canonical data. All structural constants
and compact source support are chosen before the grading parameters. -/
theorem G01_of_canonicalInputs (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (initial : BoundaryFittedMesh Ω)
    (k : ℕ) (hk : 1 ≤ k) (S : EnclosedSeed d k)
    (I : S.CanonicalInputs (show 0 < k by omega))
    (ell : ℝ) (hell : 0 < ell) : ExactAffineStrong Ω k hd ell := by
  obtain ⟨P⟩ := exact_affine_supply_from_inputs hd Ω hΩ hne initial k (by omega) S I
  refine ⟨P.constants, ?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A⟩ := P.select hd ell Λ ν hell hΛ hν
  have he : A.family.Exact := by
    intro J
    rw [A.stage_eq J] <;> rfl
  have ha : A.family.Affine := by
    intro J
    rw [A.stage_eq J] <;> trivial
  have happrox := exact_affine_family_approximation Ω hΩ k hk hd
    .nonnegative P.constants ell Λ ν A.family he ha
  have hg := Geometry.gradientConverges_of_H01Approximation A.family happrox
  have hH := Geometry.H01Converges_of_gradientConverges A.family hΩ hg
  exact ⟨A.family, he, ha, happrox, hg, hH⟩

end RitzPk.Completion.Public
