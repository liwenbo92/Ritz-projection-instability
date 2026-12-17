import RitzPk.EveryGrade
import RitzPk.FamilyBasic
import RitzPk.HistorySource

/-!
# A single nested fixed-map family with bounded and continuous inputs

The supplied realization is used literally, including its reference
parametrizations. The complete physical spaces are nested by inclusion,
without changing variables. The continuous input uses 1/(j+1) in this
same order. There is no assertion about uniform pointwise derivatives
for arbitrary bi-Lipschitz charts.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open Completion Completion.Public RitzMain.Analysis.Sobolev Set Filter MeasureTheory
open scoped Topology Distributions
variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
    {C : StructuralConstants d D} {hd : 2 ≤ d} {ell Λ ν : ℝ}

open Completion.Geometry Completion.Geometry.PersistentFrozen RitzMain.Analysis.ScaleSelection

structure NestedChoice (R : FixedRealization D) (F : StrongFamily D k hd .nonnegative C ell Λ ν)
    (M : ℕ → MappedMesh D) where
  signal : ℝ
  reaction : ℝ
  factor : C.signal = signal*C.growth/reaction
  packet : LocalizedSeries M k C.support signal C.growth reaction (2*C.sourceEnergy)
  same : ∀ j, (F.source j : E d → ℝ) = ((packet.cert j).input : E d → ℝ)
  rates : FamilyBasicRates packet.family hd
  grades : EveryGrade M Λ ν
  offset : ℕ
  slope : ℕ
  gap : 2 ≤ slope
  reservoir : PersistentReference.Grid.InitialReservoir R
  level_pos : ∀ j, 1 ≤ linearLevel offset slope j
  host : ∀ j, packet.body j = (anchorCell reservoir (linearLevel offset slope j) (level_pos j)).cell
  literal : ∀ j, ∃ S : Completion.Geometry.PersistentFixed.RawSubdivision R, S.mesh = M j
  initialSpace : ∀ l j, (R.mesh.pkStage l).V ≤ ((M j).pkStage l).V
  everyDegree : ∀ l, Monotone (fun j => (show Submodule ℝ (H01 D) from ((M j).pkStage l).V))

theorem NestedChoice.actual {F : StrongFamily D k hd .nonnegative C ell Λ ν}
    {M : ℕ → MappedMesh D} (X : NestedChoice R F M) (u : H01 D) (j : ℕ) :
    familyOutput X.packet.family hd u j =
      (physicalEssentialSup D (mappedRitz hd k (M j) u)).toReal := rfl

theorem NestedChoice.generations {F : StrongFamily D k hd .nonnegative C ell Λ ν}
    {M : ℕ → MappedMesh D} (T : NestedChoice R F M)
    (h : MappedSequence F M (fun j => (T.packet.cert j).input)) :
    GenerationEstimates hd M (fun j => (T.packet.cert j).input) ell Λ ν
      (T.signal/T.reaction) C.growth (2*C.sourceEnergy) k :=
  T.packet.generations h T.grades

set_option maxHeartbeats 2500000 in
theorem nestedOnRows (hd : 3 ≤ d) {hd2 : 2 ≤ d}
    {I : PersistentReference.Grid.InitialReservoir R} {seed : EnclosedSeed d k}
    {G : PacketBank I seed}
    {A : Completion.Geometry.PersistentFixed.BirthBudget I (G.toSiblingBank hd2)}
    (P : FamilyData hd2 G A) (W : Completion.PersistentFixed.Clock P.scheduled Λ ν 0)
    (hk : 1 ≤ k) (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ (F : StrongFamily D k hd2 .nonnegative P.scheduled.structural ell Λ ν)
      (X : FixedFamilyExtras R k hd2 P.scheduled.structural ell Λ ν F) (T : NestedChoice R F X.mesh),
      F.Exact ∧ F.LiteralSpaceNested ∧
      MappedSequence F X.mesh (fun j => (T.packet.cert j).input) ∧
      T.signal = G.frozen.signal ∧ T.reaction = G.frozen.reaction ∧
      X.mesh = (P.scheduledHistory W).mesh := by
  let H := P.scheduledHistory W
  obtain ⟨F,hF,hsrc⟩ := Completion.PersistentFixed.History.withSource W H hd2 ell hell hΛ hν
  let S : Completion.PersistentFixed.Selected R k P.scheduled 0 hd2 ell Λ ν := ⟨W,H,F,hF⟩
  obtain ⟨ha,hg,hc⟩ := S.convergence_of_allLater (allLater_H01Approximation hd2 G A W.unitRow k hk)
  let X : FixedFamilyExtras R k hd2 P.scheduled.structural ell Λ ν F := {
    mesh := H.mesh
    stage := hF
    unchanged := H.unchanged
    referenceRefinement := fun j => H.refinement j k
    approximation := ha
    gradientConvergence := hg
    H01Convergence := hc }
  let Q := P.scheduledSeries W hd
  let T : NestedChoice R F X.mesh := {
    signal := G.frozen.signal
    reaction := G.frozen.reaction
    factor := rfl
    packet := Q
    same := hsrc
    rates := fixedFamilyBasicRates Q.family hd2
    grades := everyGrade_of_clock W hΛ hν H.minimum H.maximum
    offset := W.offset
    slope := W.slope
    gap := W.slope_ge_two
    reservoir := I
    level_pos := W.level_positive
    host := fun _ => rfl
    literal := fun j => ⟨raw hd2 G A W.unitRow j,rfl⟩
    initialSpace := H.original_fullSpace_le
    everyDegree := H.fullSpace_monotone }
  refine ⟨F,X,T,S.exactDomain,S.literalSpaceNested,?_,rfl,rfl,rfl⟩
  obtain ⟨u,hu⟩ := explicit_of_mapped F X.mesh hF ha hg hc
  have he : u = fun j => (T.packet.cert j).input := by
    funext j
    exact DFunLike.ext' ((hu.sameSource j).trans (T.same j))
  rwa [← he]

set_option maxHeartbeats 2500000 in
theorem fixedInputsWithReaction (hd : 3 ≤ d) (R : FixedRealization D)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : StructuralConstants d D) (c B : ℝ), 0 < c ∧ 0 < B ∧
    ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (F : StrongFamily D k (by omega) .nonnegative C ell Λ ν)
      (X : FixedFamilyExtras R k (by omega) C ell Λ ν F) (T : NestedChoice R F X.mesh),
      T.signal = c ∧ T.reaction = B ∧
      GenerationEstimates (by omega) X.mesh (fun j => (T.packet.cert j).input) ell Λ ν
        (c/B) C.growth (2*C.sourceEnergy) k ∧
      F.Exact ∧ F.LiteralSpaceNested ∧
      MappedSequence F X.mesh (fun j => (T.packet.cert j).input) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨seed⟩ := enclosedSeedExists d k hd2 hk
  let I := PersistentReference.Grid.initialReservoir (by omega : 0 < d) R
  obtain ⟨G,⟨A⟩⟩ := prepared_rows_of_seed hd2 I seed hk
  obtain ⟨P⟩ := familyData_exists hd2 G A
  refine ⟨P.scheduled.structural,G.frozen.signal,G.frozen.reaction,G.frozen.signal_pos,
    G.frozen.reaction_pos,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨W⟩ := Completion.PersistentFixed.clock_exists P.scheduled Λ ν hΛ hν 0
  obtain ⟨F,X,T,he,hn,hm,hs,hr,_⟩ := nestedOnRows hd P W.delayed hk hell hΛ hν
  refine ⟨F,X,T,hs,hr,?_,he,hn,hm⟩
  rw [← hs,← hr]
  exact T.generations hm

theorem strongInstabilityFixedInputs (hd : 3 ≤ d) (R : FixedRealization D)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : StructuralConstants d D, ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (F : StrongFamily D k (by omega) .nonnegative C ell Λ ν)
      (X : FixedFamilyExtras R k (by omega) C ell Λ ν F) (T : NestedChoice R F X.mesh),
      F.Exact ∧ F.LiteralSpaceNested ∧
      MappedSequence F X.mesh (fun j => (T.packet.cert j).input) := by
  obtain ⟨C,_,_,_,_,h⟩ := fixedInputsWithReaction hd R k hk
  refine ⟨C,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨F,X,T,_,_,_,he,hn,hm⟩ := h ell hell Λ ν hΛ hν
  exact ⟨F,X,T,he,hn,hm⟩

end RitzPk
