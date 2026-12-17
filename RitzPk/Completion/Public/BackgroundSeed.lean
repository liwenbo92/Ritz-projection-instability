import RitzPk.Completion.Public.ExactAffineBase
import RitzPk.Completion.Core.BackgroundConstruction
import RitzPk.Completion.Geometry.Approximation

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzMain.Analysis.ScaleSelection
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def BackgroundStrong (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hd : 2 ≤ d) (k : ℕ) (ell : ℝ) : Prop :=
  ∃ P : PreservingBackgroundSupply G hΩ k,
    ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ A : SelectedAffineFamily P.data hd ell Λ ν,
        A.family.H01Approximation ∧ A.family.GradientConverges ∧ A.family.H01Converges

/-- The same background construction from its actual supplied all-degree
seed. This common assembler permits dimension-specific producers to be
checked without depending on the all-dimension seed dispatcher. -/
theorem G20_of_enclosedSeed (hd : 2 ≤ d) (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (k : ℕ) (hk : 1 ≤ k)
    (S : EnclosedSeed d k) (ell : ℝ) (hell : 0 < ell) : BackgroundStrong G hΩ hd k ell := by
  obtain ⟨I⟩ := S.canonicalInputs (by omega) hd
  obtain ⟨P⟩ := background_supply_from_seed hd G hΩ hne k (by omega) S I
  refine ⟨P, ?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A⟩ := P.data.select hd ell Λ ν hell hΛ hν
  have haff : A.family.Affine := by
    intro J
    rw [A.stage_eq J]
    trivial
  have happrox := inner_affine_family_approximation Ω k hk hd .nonnegative
    P.data.constants ell Λ ν A.family haff
    (P.selected_compact_exhaustion hd ell Λ ν A)
  have hg := Geometry.gradientConverges_of_H01Approximation A.family happrox
  exact ⟨A, happrox, hg, Geometry.H01Converges_of_gradientConverges A.family hΩ hg⟩

/-- All geometry here comes from the SAME P and SAME selected level.
It is not inferred from the diameter envelope alone. -/
theorem G20_boundary_geometry (hd : 2 ≤ d)
    (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (k : ℕ)
    (P : PreservingBackgroundSupply G hΩ k) (ell Λ ν : ℝ)
    (A : SelectedAffineFamily P.data hd ell Λ ν) (J : ℕ) :
    let m := linearLevel A.n0 A.slope J
    let M := (P.data.supply.complete m (A.ready J) J).mesh
    G.a₀ * dyadic (G.start+m) ≤ M.maxDiameter ∧
    deepInterior (Ω : Set (E d)) ((G.geom/G.a₀^2)*M.maxDiameter^2) ⊆
      backgroundDomain G m ∧
    hausdorffDist (frontier (backgroundDomain G m : Set (E d)))
      (frontier (Ω : Set (E d))) ≤ (G.geom/G.a₀^2)*M.maxDiameter^2 ∧
    ∀ s : simplicialTopCells M.complex,
      ∀ z ∈ simplicialTopCellHull M.complex s ∩ frontier (backgroundDomain G m : Set (E d)),
      infDist z (frontier (Ω : Set (E d))) ≤
        (G.geom/G.a₀^2)*Metric.diam (simplicialTopCellHull M.complex s)^2 :=
  P.boundary_geometry hd hne _ (A.ready J) J

end RitzPk.Completion.Public
