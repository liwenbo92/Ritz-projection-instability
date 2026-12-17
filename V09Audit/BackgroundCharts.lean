import RitzPk.PreservedHost

/-! C.1 keeps the selected open set itself. Chart data are optional. -/
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open scoped NNReal

theorem selected_background_charts {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
    {G : AdmissibleRitzBackground Ω} {hΩ : Bornology.IsBounded (Ω : Set (E d))}
    {hd : 2 ≤ d} {ell Λ ν : ℝ}
    (P : PreservingBackgroundSupply G hΩ k)
    (A : SelectedAffineFamily P.data hd ell Λ ν) (J : ℕ) :
    let n := G.start + linearLevel A.n0 A.slope J
    (A.family.stage J).trial.D = G.D n ∧
    ∀ (r : ℝ) (L : ℝ≥0), HasUniformLipschitzBoundary (G.D n : Set (E d)) r L ↔
      HasUniformLipschitzBoundary ((A.family.stage J).trial.D : Set (E d)) r L := by
  rw [A.stage_eq J]
  exact ⟨rfl, fun _ _ => Iff.rfl⟩

end RitzPk.Completion.Public
