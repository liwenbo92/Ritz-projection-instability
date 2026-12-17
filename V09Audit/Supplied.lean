import V09Audit.Presentation
import V09Audit.Volume

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace RitzPk.FitV8.Weak.History
open RitzMain.Analysis.Sobolev RitzMain.Geometry Completion Completion.Public Completion.Geometry
open Completion.Public.PolynomialHistory Set
variable {n q : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

theorem appendix_E3 (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (hne : (Ω : Set (E (n+1))).Nonempty)
    (hr : HasOneSidedRegularBoundary (Ω : Set (E (n+1))) q)
    (U : BoundaryRegularRealization Ω 1)
    (reg : ∀ i, RegularCellExtension (U.mesh.T i) q)
    (host : ∃ i, U.mesh.WholeMapAffine i)
    (good : FavorablePowerWindows (fullVolumeModulus U.toRegularRealization.toFixedRealization q)) :
    ∃ (P : BoundaryPresentation Ω q) (J : P.MixedJoins q) (T : ReconstructedBoundaryReference P),
      J.selected = ∅ ∧ T.realization = U.toRegularRealization.toFixedRealization ∧
      ∃ (B : TopologicalSpace.Opens (E (n+1))), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
      ∃ K : Set (E (n+1)), IsCompact K ∧ K ⊆ interior T.core ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
        (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support = K ∧
        ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν → Result J T C G H hd b M ell Λ ν := by
  obtain ⟨P,rfl,J,hJ⟩ := P18.local_presentation hd hq U hne hr reg
  obtain ⟨i,hi⟩ := host
  obtain ⟨I⟩ := reservoir_of_whole_cell P.realization.toRegularRealization.toFixedRealization i hi
  let T := unchangedVolume P I
  exact ⟨P,J,T,hJ,rfl,volume_windows hd hq J T reg good⟩
end RitzPk.FitV8.Weak.History
end
