import RitzPk.Completion.Public.PolynomialCommonVolume
import RitzPk.Completion.Public.PolynomialSingleSupply
import RitzPk.Completion.Public.PolynomialMaterial
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem favorable_polynomial_from_seed (hd : 2 ≤ d) (q : ℕ) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (joins : P.MixedJoins q)
    (hgood : FavorableLowerDensity (commonBoundaryModulus P))
    (hne : (Ω : Set (E d)).Nonempty)
    (seeds : ∀ k : ℕ, 1 ≤ k → Nonempty (EnclosedSeed d k)) :
    ∃ R : ReconstructedBoundaryReference P,
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        PolynomialStrong R.realization R.core joins.selected B q k hd ell .holderBelowOne := by
  obtain ⟨U⟩ := PolynomialHistory.common_volume_exists hd hq P joins hne
    seeds
  exact ⟨U.R, U.B, U.contains, U.bounded, fun k hk ell hell => U.favorable hd hq hgood hk hell⟩

end RitzPk.Completion.Public
