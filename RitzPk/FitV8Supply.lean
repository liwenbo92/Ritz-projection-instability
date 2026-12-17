import RitzPk.FitV8Restore
import RitzPk.RadialHostV5Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.RawSupply.OnReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal

variable {d k : ℕ} {O : TopologicalSpace.Opens (E d)} (S : OnReference O)
  {hd : 2 ≤ d} {C : StructuralConstants d S.ambient} {Λ ν : ℝ}
  {F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν}
  {G : P27CompletionConstants}

open Completion.Public.SuppliedLocalized

theorem one_family (hd : 2 ≤ d) (hne : (O : Set (E d)).Nonempty) :
    ∃ H : HostSelection O (S.data.family (by omega)), ∀ k, 1 ≤ k →
      ∃ C : StructuralConstants d S.ambient, C.support = H.compact ∧
      ∃ G : P27CompletionConstants, ∃ A : SuppliedNormalized.InsertionConstants,
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ Y : Finished S.data hd H k C G A Λ ν, Localized Y ∧
          DomainV5.BothInputs S.originalInside Y.family ∧
          S.Actual Y.family G (linearLevel ((S.data.plan (by omega)).shift + Y.offset) Y.slope) := by
  obtain ⟨H,h⟩ := supplied_separated hd hne S.data
  refine ⟨H,?_⟩
  intro k hk
  obtain ⟨C,hC,G,A,hY⟩ := h k hk
  refine ⟨C,hC,G,A,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨Y,hL,hB⟩ := hY Λ ν hΛ hν
  refine ⟨Y,hL,hB,?_⟩
  rw [translated_linear]
  refine S.actual_of_jets _ (fun j => (Y.insert j).replacement) Y.stage Y.jets ?_ hL.2
  rw [hC]
  exact hL.1

set_option maxHeartbeats 1600000 in
theorem countable (hd3 : 3 ≤ d) (hne : (O : Set (E d)).Nonempty)
    (collection : ℕ → OnReference O) (ε : ℝ) (hε : 0 < ε) :
    let hd : 2 ≤ d := by omega
    ∃ U : CommonInput O ε, ‖H01_gradient O U.u‖ < ε ∧ (∀ x, U.value x ≤ 1) ∧
      ∀ a k : ℕ, 1 ≤ k → let S := collection a
      ∃ C : StructuralConstants d S.ambient, tsupport U.value ⊆ C.support ∧
        C.support ⊆ (O : Set (E d)) ∧
        ∃ G : P27CompletionConstants, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ (F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν)
          (X : PrescribedEntryExtras (S.data.entry (by omega)) U G k hd C Λ ν F),
          FixedInputGrowth F (H01_inclusion S.originalInside U.u) ∧
          DomainV5.BothInputs S.originalInside F ∧ SeparatedAt X ∧
          S.Actual F G (linearLevel ((S.data.plan (by omega)).shift + X.offset) X.slope) := by
  intro hd
  obtain ⟨x,r,hr,hB,U,_,_,hu,he,_,h⟩ :=
    countable_backgrounds hd3 hne (fun a => (collection a).data) ε hε
  refine ⟨U,he,hu,?_⟩
  intro a k hk S
  obtain ⟨C,hC,hsub,G,hF⟩ := h a k hk
  refine ⟨C,hC,hsub.trans ((closedBall_subset_closedBall (by linarith : r/2 ≤ r)).trans hB),G,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,hg,hb,X,hX⟩ := hF Λ ν hΛ hν
  exact ⟨F,X,hg,hb,hX,S.catalogue_original X hX⟩

end RitzPk.RawSupply.OnReference
