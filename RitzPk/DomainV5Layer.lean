import RitzPk.DomainV5Metric

noncomputable section
set_option autoImplicit false
namespace RitzPk.DomainV5
open Completion Completion.Public Completion.Geometry Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set
open Completion.Geometry.PersistentReference Completion.Geometry.PersistentCommonInput
open scoped Topology Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {hd : 2 ≤ d} {C : StructuralConstants d D} {ell Λ ν : ℝ}

def Sites (F : StrongFamily D k hd .nonnegative C ell Λ ν) : Prop :=
  ∃ A : ℕ → Set (E d), Nonempty (SeparatedHosts D C.support A) ∧
    ∀ j, tsupport (F.source j : E d → ℝ) ⊆ A j

theorem row_sites {I : Grid.InitialReservoir R} {S : EnclosedSeed d k}
    {G : PacketBank I S} {A : Completion.Geometry.PersistentFixed.BirthBudget I (G.toSiblingBank hd)}
    (W : RowClock) (gap : ∀ i j, i < j → W.level i + 2 ≤ W.level j)
    (F : StrongFamily D k hd .nonnegative C ell Λ ν)
    (hs : I.support = C.support)
    (he : ∀ j, (F.source j : E d → ℝ) =
      ((states hd G A W j).certificate.input : E d → ℝ)) : Sites F := by
  refine ⟨fun j => (anchorCell I (W.level j) (W.level_pos j)).cell,?_,?_⟩
  · rw [← hs]
    exact ⟨separatedSiblings I (by omega) W.level W.level_pos gap⟩
  intro j
  rw [he,states_input]
  refine (extendedTest_support (G.inside (W.level j) (W.level_pos j)) (G.localInput (W.level j) (W.level_pos j) (W.depth j))).trans ?_
  rw [G.localHost_eq_anchor]
  exact interior_subset

def Situated (R : FixedRealization D) (hd : 2 ≤ d) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants d D) (b D₀ : ℝ), 0 < b ∧ 0 < D₀ ∧
    ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily D k hd .nonnegative C ell Λ ν)
        (X : FixedFamilyExtras R k hd C ell Λ ν F)
        (L : BoundaryLayerGeometry X.mesh), L.constant ≤ b ∧ (∀ j, Canonical (X.mesh j) D₀) ∧
        F.Exact ∧ F.LiteralSpaceNested ∧ Sites F ∧
        (∀ l, Monotone (fun j => (show Submodule ℝ (H01 D) from ((X.mesh j).pkStage l).V))) ∧
        ∃ w, MappedSequence F X.mesh w

set_option maxHeartbeats 2400000 in
theorem situated {O : Order R.mesh} {N : ℕ} (hd : 2 ≤ d)
    (h : GridAffinity R O N) : Situated R hd := by
  intro k hk
  obtain ⟨l,I,hinit⟩ := Plateau.reservoir (by omega : 0 < d) R O N
  obtain ⟨seed⟩ := enclosedSeedExists d k hd hk
  obtain ⟨G,⟨A⟩⟩ := prepared_rows_of_seed hd I seed hk
  obtain ⟨P⟩ := familyData_exists hd G A
  obtain ⟨b,hb,hL⟩ := h.layer_on_frozen_rows hd (RegularBoundaryVolume.linear R) l hinit P
  obtain ⟨D₀,h0,hmetrics⟩ := row_metric hd G A
  refine ⟨P.scheduled.structural,b,D₀,hb,h0,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨W₀⟩ := Completion.PersistentFixed.clock_exists P.scheduled Λ ν hΛ hν 0
  let W := W₀.delayed
  let H := P.scheduledHistory W
  obtain ⟨F,hF,hsrc⟩ := Completion.PersistentFixed.History.withSource W H hd ell hell hΛ hν
  let S : Completion.PersistentFixed.Selected R k P.scheduled 0 hd ell Λ ν := ⟨W,H,F,hF⟩
  obtain ⟨ha,hg,hc⟩ := S.convergence_of_allLater (allLater_H01Approximation hd G A W.unitRow k hk)
  let X : FixedFamilyExtras R k hd P.scheduled.structural ell Λ ν F :=
    ⟨H.mesh,hF,H.unchanged,fun j => H.refinement j k,ha,hg,hc⟩
  obtain ⟨L,hl⟩ := hL W.unitRow
  exact ⟨F,X,L,hl,hmetrics W.unitRow,S.exactDomain,S.literalSpaceNested,
    row_sites (G := G) (A := A) W.unitRow W.two_gap F rfl hsrc,
    H.fullSpace_monotone,explicit_of_mapped F X.mesh hF ha hg hc⟩

variable {O : Order R.mesh} {N : ℕ}

def SeriesLayer (R : FixedRealization D) (hd : 2 ≤ d) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (C : StructuralConstants d D) (B D₀ : ℝ), 0 < B ∧ 0 < D₀ ∧
    ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (F : StrongFamily D k hd .nonnegative C ell Λ ν)
      (X : FixedFamilyExtras R k hd C ell Λ ν F) (T : NestedChoice R F X.mesh)
      (L : BoundaryLayerGeometry X.mesh), L.constant ≤ B ∧ (∀ j, Canonical (X.mesh j) D₀) ∧ Sites F ∧ F.Exact ∧ F.LiteralSpaceNested ∧
      MappedSequence F X.mesh (fun j => (T.packet.cert j).input)

set_option maxHeartbeats 1800000 in
theorem seriesLayer (hd : 3 ≤ d) (h : GridAffinity R O N) :
    SeriesLayer R (by omega) := by
  have hd2 : 2 ≤ d := by omega
  intro k hk
  obtain ⟨l,I,hinit⟩ := Plateau.reservoir (by omega : 0 < d) R O N
  obtain ⟨S⟩ := enclosedSeedExists d k hd2 hk
  obtain ⟨G,⟨A⟩⟩ := prepared_rows_of_seed hd2 I S hk
  obtain ⟨P⟩ := familyData_exists hd2 G A
  obtain ⟨B,hB,hL⟩ := h.layer_on_frozen_rows hd2 (RegularBoundaryVolume.linear R) l hinit P
  obtain ⟨D₀,h0,hmetrics⟩ := row_metric hd2 G A
  refine ⟨P.scheduled.structural,B,D₀,hB,h0,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨W⟩ := Completion.PersistentFixed.clock_exists P.scheduled Λ ν hΛ hν 0
  obtain ⟨F,X,T,he,hn,hm,_,_,hx⟩ := nestedOnRows hd P W.delayed hk hell hΛ hν
  have hbound : ∃ L : BoundaryLayerGeometry X.mesh, L.constant ≤ B := by
    rw [hx]
    exact hL W.delayed.unitRow
  obtain ⟨L,hb⟩ := hbound
  refine ⟨F,X,T,L,hb,?_,?_,he,hn,hm⟩
  · rw [hx]
    exact hmetrics W.delayed.unitRow
  · exact ⟨T.packet.body,⟨T.packet.hosts⟩,fun j => by rw [T.same]; exact T.packet.support j⟩

end RitzPk.DomainV5
