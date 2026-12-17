import RitzPk.DomainV5Layer
noncomputable section
set_option autoImplicit false
namespace RitzPk.DomainV5.FixedV09
open Completion Completion.Public Completion.Geometry Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set
open Completion.Geometry.PersistentReference Completion.Geometry.PersistentCommonInput
open scoped Topology Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {hd : 2 ≤ d} {C : StructuralConstants d D} {ell Λ ν : ℝ}

def Nested (R : FixedRealization D) (hd : 2 ≤ d) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants d D) (D₀ : ℝ), 0 < D₀ ∧
    ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily D k hd .nonnegative C ell Λ ν)
        (X : FixedFamilyExtras R k hd C ell Λ ν F), (∀ j, Canonical (X.mesh j) D₀) ∧
        F.Exact ∧ F.LiteralSpaceNested ∧ Sites F ∧
        (∀ l, Monotone (fun j => (show Submodule ℝ (H01 D) from ((X.mesh j).pkStage l).V))) ∧
        ∃ w, MappedSequence F X.mesh w

set_option maxHeartbeats 2400000 in
theorem nested (hd : 2 ≤ d) (R : FixedRealization D) : Nested R hd := by
  intro k hk
  let I := Grid.initialReservoir (by omega : 0 < d) R
  obtain ⟨seed⟩ := enclosedSeedExists d k hd hk
  obtain ⟨G,⟨A⟩⟩ := prepared_rows_of_seed hd I seed hk
  obtain ⟨P⟩ := familyData_exists hd G A
  obtain ⟨D₀,h0,hmetrics⟩ := row_metric hd G A
  refine ⟨P.scheduled.structural,D₀,h0,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨W₀⟩ := Completion.PersistentFixed.clock_exists P.scheduled Λ ν hΛ hν 0
  let W := W₀.delayed
  let H := P.scheduledHistory W
  obtain ⟨F,hF,hsrc⟩ := Completion.PersistentFixed.History.withSource W H hd ell hell hΛ hν
  let S : Completion.PersistentFixed.Selected R k P.scheduled 0 hd ell Λ ν := ⟨W,H,F,hF⟩
  obtain ⟨ha,hg,hc⟩ := S.convergence_of_allLater (allLater_H01Approximation hd G A W.unitRow k hk)
  let X : FixedFamilyExtras R k hd P.scheduled.structural ell Λ ν F :=
    ⟨H.mesh,hF,H.unchanged,fun j => H.refinement j k,ha,hg,hc⟩
  exact ⟨F,X,hmetrics W.unitRow,S.exactDomain,S.literalSpaceNested,
    row_sites (G := G) (A := A) W.unitRow W.two_gap F rfl hsrc,
    H.fullSpace_monotone,explicit_of_mapped F X.mesh hF ha hg hc⟩

end RitzPk.DomainV5.FixedV09
