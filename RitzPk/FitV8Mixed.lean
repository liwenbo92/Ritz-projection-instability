import RitzPk.FitV8Lift
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public
open Completion.Public.PolynomialHistory Set Filter
open scoped Topology

variable {n q : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

def MixedMotion (hd : 2 ≤ n+1) (P : BoundaryPresentation Ω q) (J : P.MixedJoins q) : Prop :=
  ∃ (Y : ProjectedCatalogue hd P) (L : UniversalReferenceClock Y.T.realization q)
      (B : TopologicalSpace.Opens (E (n+1))),
    Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    IsCompact Y.I.support ∧ Y.I.support ⊆ (Ω : Set (E (n+1))) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
      (H : PersistentHistoryConstants (n+1) k), C.support = Y.I.support ∧
      ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν →
        ∃ (F : StrongFamily B k hd .nonnegative C ell Λ ν)
          (X : PolynomialHistory.Reading Y.T.realization J.selected q G H F),
          Nonempty (PersistentUniversalClock X.persistent (X.original.symm ▸ L)) ∧
          (∀ j, Y.I.support ⊆ ((F.stage j).trial.D : Set (E (n+1)))) ∧ FullLimits X.motion X.history

theorem mixedMotion (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (hP : P.HolderBelowOne) (J : P.MixedJoins q)
    (hne : (Ω : Set (E (n+1))).Nonempty) : MixedMotion hd P J := by
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists P.realization.mesh.bounded
  obtain ⟨Y⟩ := projected_catalogue hd hq P hne
  obtain ⟨L⟩ := universalPolynomialClock_exists q hq _ (Y.subpower hP) 1 zero_lt_one
  let K : UniversalReferenceClock Y.T.realization q :=
    ⟨1,zero_lt_one,Y.regular,Y.subpower hP,L⟩
  refine ⟨Y,K,B,hB,hb,Y.I.support_compact,Y.I.support_inside,?_⟩
  intro k hk
  have hs := retain_supply hd hq J Y hB hb hbuf hk
  rw [single_dilation] at hs
  obtain ⟨Z,hZ⟩ := hs
  refine ⟨Z.C,Z.G,Z.H,hZ,?_⟩
  intro ell Λ ν hell hΛ hν
  obtain ⟨F,X,hX⟩ := Z.universal K rfl hell hΛ hν
  exact ⟨F,X,hX,fun j => hZ ▸ F.supportInside j,limits X.motion hb X.history⟩

end RitzPk.FitV8
