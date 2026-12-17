import RitzPk.Completion.Core.CanonicalProduction
import RitzPk.Completion.Core.AffineConstructionInputs
import RitzPk.Completion.Core.CompactClearance
import RitzPk.Completion.Core.BackgroundInsertionSupply
import RitzMain.Realization.SmoothBackgroundConstruction

/-! All-degree insertion into one already fixed verified background.
Every boundary-contact top cell is preserved, including contact at an
edge or vertex.  New positive and energy fields are produced separately
from the original P1 `BackgroundRitzEntry`. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open RitzMain.Analysis.ScaleSelection
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem background_supply_from_seed (hd : 2 ≤ d)
    (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (k : ℕ) (hk : 0 < k)
    (S : EnclosedSeed d k) (I : S.CanonicalInputs hk) :
    Nonempty (PreservingBackgroundSupply G hΩ k) := by
  cases d with
  | zero => omega
  | succ n => exact S.canonical_background_supply hk I hd Ω G hΩ hne

namespace PreservingBackgroundSupply
variable {G : AdmissibleRitzBackground Ω}
  {hΩ : Bornology.IsBounded (Ω : Set (E d))} {k : ℕ}
  (P : PreservingBackgroundSupply G hΩ k)

theorem boundary_geometry (hd : 2 ≤ d) (hne : (Ω : Set (E d)).Nonempty)
    (m : ℕ) (hm : P.data.start ≤ m) (J : ℕ) :
    let M := (P.data.supply.complete m hm J).mesh
    G.a₀ * dyadic (G.start+m) ≤ M.maxDiameter ∧
    deepInterior (Ω : Set (E d)) ((G.geom/G.a₀^2)*M.maxDiameter^2) ⊆
      backgroundDomain G m ∧
    hausdorffDist (frontier (backgroundDomain G m : Set (E d)))
      (frontier (Ω : Set (E d))) ≤ (G.geom/G.a₀^2)*M.maxDiameter^2 ∧
    ∀ s : simplicialTopCells M.complex,
      ∀ z ∈ simplicialTopCellHull M.complex s ∩ frontier (backgroundDomain G m : Set (E d)),
      infDist z (frontier (Ω : Set (E d))) ≤
        (G.geom/G.a₀^2)*Metric.diam (simplicialTopCellHull M.complex s)^2 := by
  exact G.final_boundary_geometry (by omega) hΩ hne (G.start+m)
    (Nat.le_add_right _ _) (P.nonempty m hm) _ (P.contact m hm J)

/-- Actual compact exhaustion follows from the original quadratic
clearance and the retained cofinal linear level.  Neither mesh nesting
nor a new background, density, or Ritz hypothesis is used. -/
theorem selected_compact_exhaustion (hd : 2 ≤ d) (ell Λ ν : ℝ)
    (A : SelectedAffineFamily P.data hd ell Λ ν) :
    ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      ∀ᶠ J in atTop, K ⊆ ((A.family.stage J).trial.D : Set (E d)) := by
  intro K hK hinside
  by_cases hne : K.Nonempty
  · have hfront := bounded_open_frontier_nonempty (by omega : 0 < d)
      Ω hΩ (hne.mono hinside)
    have hlevel : Tendsto (fun J => G.start + linearLevel A.n0 A.slope J)
        atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro N
      filter_upwards [(linearLevel_tendsto A.n0 A.slope
        (by have := A.slope_ge_two; omega)).eventually (eventually_ge_atTop N)]
        with J hJ
      exact hJ.trans (Nat.le_add_left _ _)
    have herror : Tendsto (fun J =>
        G.geom * dyadic (G.start + linearLevel A.n0 A.slope J)^2) atTop (𝓝 0) := by
      simpa only [pow_two, zero_mul, mul_zero, Function.comp_apply] using
        ((dyadic_tendsto_zero.comp hlevel).pow 2).const_mul G.geom
    apply compact_exhaustion_of_clearance hfront
      (fun J => ((A.family.stage J).trial.D : Set (E d))) _ herror
      (Filter.Eventually.of_forall (fun J => ?_)) K hK hinside
    rw [A.stage_eq J]
    exact G.deep _ (Nat.le_add_right _ _)
  · have hempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact Filter.Eventually.of_forall (fun _ => by simp only [hempty, empty_subset])

end PreservingBackgroundSupply
end RitzPk.Completion
