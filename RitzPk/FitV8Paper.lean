import RitzPk.FitV8Log
noncomputable section
set_option autoImplicit false
namespace RitzPk.RawSupply.Background
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal
open Completion.Public.SuppliedLocalized

variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

theorem one_family (B : Background O) (hd : 2 ≤ d) (hne : (O : Set (E d)).Nonempty) :
    let S := B.supply hd
    ∃ H : HostSelection O (S.data.family (by omega)), ∀ k, 1 ≤ k →
      ∃ C : StructuralConstants d S.ambient, C.support = H.compact ∧
      ∃ G : P27CompletionConstants, ∃ A : SuppliedNormalized.InsertionConstants,
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ Y : Finished S.data hd H k C G A Λ ν, Localized Y ∧
          DomainV5.BothInputs S.originalInside Y.family ∧
          S.Actual Y.family G (linearLevel ((S.data.plan (by omega)).shift + Y.offset) Y.slope) :=
  @OnReference.one_family d O (B.supply hd) hd hd hne

theorem countable (hd3 : 3 ≤ d) (hne : (O : Set (E d)).Nonempty)
    (collection : ℕ → Background O) (ε : ℝ) (hε : 0 < ε) :
    let hd : 2 ≤ d := by omega
    ∃ U : CommonInput O ε, ‖H01_gradient O U.u‖ < ε ∧ (∀ x, U.value x ≤ 1) ∧
      ∀ a k : ℕ, 1 ≤ k → let S := (collection a).supply hd
      ∃ C : StructuralConstants d S.ambient, tsupport U.value ⊆ C.support ∧
        C.support ⊆ (O : Set (E d)) ∧
        ∃ G : P27CompletionConstants, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ (F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν)
          (X : PrescribedEntryExtras (S.data.entry (by omega)) U G k hd C Λ ν F),
          FixedInputGrowth F (H01_inclusion S.originalInside U.u) ∧
          DomainV5.BothInputs S.originalInside F ∧ SeparatedAt X ∧
          S.Actual F G (linearLevel ((S.data.plan (by omega)).shift + X.offset) X.slope) :=
  OnReference.countable hd3 hne (fun a => (collection a).supply (by omega)) ε hε

end RitzPk.RawSupply.Background
