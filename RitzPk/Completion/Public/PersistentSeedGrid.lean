import RitzPk.Completion.Public.PersistentPatchSurvival
import RitzPk.Completion.Geometry.PersistentFixedRaw

/-! The unlifted, actually inserted patches on one fixed realization.
The general interface permits two clocks. The uniform sibling construction
in this directory uses equal clocks. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.SeedGrid
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open Set MeasureTheory
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k}

structure ReferenceRun (R : FixedRealization Ω) (A : Calibration H B) (m r : ℕ → ℕ) where
  raw : ℕ → RawSubdivision R
  transitions : Adjacent k (fun j => (raw j).mesh)
  ledger : Ledger transitions r H.descendantLower
  patch : ∀ j, RetainedPatch A j (m j) (raw j).mesh (raw j).mesh (Equiv.refl _)
  inserted : ∀ j, range (patch j).embed ⊆ ledger.fresh j
  wrapper : ∀ j t, t ∈ ledger.fresh j → t ∉ range (patch j).embed →
    H.creationLower * dyadic (r j) ≤ Metric.diam ((raw j).mesh.T t).cell
  separated : ∀ i j, i < j →
    ∀ p ∈ range (patch i).embed, ∀ t ∈ ledger.fresh j,
      AEDisjoint volume ((raw i).mesh.T p).cell ((raw j).mesh.T t).cell

end RitzPk.Completion.Public.PolynomialHistory.SeedGrid
