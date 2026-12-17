import RitzPk.Completion.Public.TwinFineGrid
import RitzPk.Completion.Public.ReturnGrids

/-!
# A fixed reconstructed reference for both regularity indices

The degree p of the presentation and the geometry degree q are independent.
The level interface imposes the required error test only when a schedule
is supplied. All geometry and placement constants are chosen before it.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev

theorem realized_grids {n p q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
    {P : BoundaryPresentation Ω p} (T : ReconstructedBoundaryReference P)
    (hd : 2 ≤ n+1) (hΩ : Ω ≤ B) (err : ℝ → ℝ)
    (seeds : ∀ k : ℕ, 1 ≤ k → Nonempty (EnclosedSeed (n+1) k)) :
    ∀ k : ℕ, 1 ≤ k → Nonempty (NodalImage.FineGrid T B k q err) := by
  intro k hk
  obtain ⟨seed⟩ := seeds k hk
  exact Twin.fine_grid (q := q) T hd hΩ hk seed err (Twin.local_grids (by omega))

end RitzPk.Completion.Public.PolynomialHistory
