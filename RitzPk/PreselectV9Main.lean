import RitzPk.PreselectV9Family
import RitzPk.RadialHostV5Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.V09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry Set MeasureTheory Filter Metric
open NodalImage RawSupply
open scoped Classical ENNReal Distributions Topology NNReal
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {P : BoundaryPresentation Ω q} {J : P.MixedJoins q}
  {ω : ℝ → ℝ}

/-- The background sequence consists of actual polynomial meshes, selected
before both the solution degree and the grading. The mesh index includes
the fixed shift from the initial normalization of the physical supply. -/
theorem theorem_9_1 (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1)))) (hne : (Ω : Set (E (n+1))).Nonempty)
    (hreg : HasIntrinsicBelowOneBoundary Ω q) :
    ∃ B : TopologicalSpace.Opens (E (n+1)), Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∃ X : Row Ω B q, ∃ (hΩ : Ω ≤ B) (K : Set (E (n+1))), IsCompact K ∧ K ⊆ (Ω : Set (E (n+1))) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ C : StructuralConstants (n+1) B, C.support = K ∧
        ∃ A : RegularGeometryConstants, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily B k hd .nonnegative C 1 Λ ν, Nonempty (X.Result hΩ A F) := by
  obtain ⟨B,hb,⟨X⟩⟩ := obtain_row hd hq hΩ hne hreg
  exact ⟨B,hb,X,X.complete hd hq hb hne⟩
end RitzPk.Completion.Public.PolynomialHistory.V09
