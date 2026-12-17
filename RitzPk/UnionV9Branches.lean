import RitzPk.UnionV9Supply
import RitzPk.FitV8Good
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Weak.History
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Geometry
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter
open scoped Topology

variable {n p q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {P : BoundaryPresentation Ω p} {hd : 2 ≤ n+1}
  {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell Λ ν : ℝ}

def Result (J : P.MixedJoins q) (T : ReconstructedBoundaryReference P)
    (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
    (H : PersistentHistoryConstants (n+1) k) (hd : 2 ≤ n+1) (b M ell Λ ν : ℝ) : Prop :=
  ∃ (F : StrongFamily B k hd .nonnegative C ell Λ ν)
    (X : PolynomialHistory.Reading T.realization J.selected q G H F),
    PathG1 X.motion X.persistent T.realization ∧ FullLimits X.motion X.history ∧
    (∀ j, EqOn (X.motion.globalHomeomorphism j) id T.core) ∧
    ∃ (m : ℕ) (hg : ThinGrade F Λ ν m),
      let V := thinExtras X.motion hg
      FullLimits V (thinHistory X.history hg) ∧ Nonempty (SharpPolynomialRates V G) ∧
      (∀ j, CompactStage V b M j ∧ TargetNormals J V G j) ∧
      (∀ j, tsupport ((thinFamily F hg).source j : E (n+1) → ℝ) ⊆ X.host (2*j+m)) ∧
      Pairwise (fun i j => Disjoint (X.host (2*i+m)) (X.host (2*j+m))) ∧
      ∀ p : ℝ, Tendsto (fun j =>
        (((thinFamily F hg).stage j).output hd ((thinFamily F hg).source j)).toReal /
          (logScale ell ((thinFamily F hg).stage j).minimum)^p) atTop atTop

theorem finish (J : P.MixedJoins q) (T : ReconstructedBoundaryReference P)
    (hq : 1 ≤ q) (hb : Bornology.IsBounded (B : Set (E (n+1)))) {b M : ℝ}
    (hcomp : Twin.Cut Ω q hd G b M)
    (F : StrongFamily B k hd .nonnegative C ell Λ ν)
    (X : PolynomialHistory.Reading T.realization J.selected q G H F)
    (run : PathG1 X.motion X.persistent T.realization)
    (hfix : ∀ j, EqOn (X.motion.globalHomeomorphism j) id T.core) :
    Result J T C G H hd b M ell Λ ν := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((hcomp X.motion X.sharp).and
    (nearest_component hq J X.motion X.selected X.sharp))
  have hg : ThinGrade F Λ ν m := fun j _ => X.grading _
  exact ⟨F,X,run,limits X.motion hb X.history,hfix,
    m,hg,limits _ hb _,⟨thinRates X.sharp hg⟩,fun j => hm (2*j+m) (by omega),
    fun j => X.support _,fun _ _ h => X.separated.disjoint (by omega),allLogs _⟩

open NodalImage
set_option maxHeartbeats 2600000 in
theorem lower (hd : 2 ≤ n+1) (hq : 2 ≤ q)
    (P : BoundaryPresentation Ω (q-1)) (hP : P.Holder 1)
    (J : P.MixedJoins q) (hne : (Ω : Set (E (n+1))).Nonempty) :
    ∃ (T : ReconstructedBoundaryReference P) (B : TopologicalSpace.Opens (E (n+1))),
      Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
        (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support ⊆ interior T.core ∧
        ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → (q:ℝ)/((q:ℝ)-1) < ν → Result J T C G H hd b M ell Λ ν := by
  obtain ⟨T,ht⟩ := projected_top_volume hd (by omega : 1 ≤ q-1) P hP hne
  obtain ⟨I,hI⟩ := RegularLocalization.initial_inside (by omega) T.realization T.coreInterior T.coreInside
  have hs := hI.trans interior_subset
  have ha : T.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell) := by
    obtain ⟨x,hx⟩ := I.subdivision.mesh.interiorsNonempty I.cell
    have hx' : x ∈ I.support := interior_subset hx
    exact T.coreAffine _ ⟨x,I.subdivision.physical_subset I.cell hx',hs hx'⟩
  obtain ⟨B,hB,hb,hbuf⟩ := buffer_exists P.realization.mesh.bounded
  refine ⟨T,B,hB,hb,?_⟩
  intro k hk
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨U,rate⟩ := Centered.rated_grid (q := q) T I ha hd hB hk seed
    (fun t : ℝ => t^((q:ℝ)-1)) (Centered.local_grids (by omega) I)
  obtain ⟨Z,hZ⟩ := Run_power_supply hs U rate hd (by omega) (by omega) hP J hB hb hbuf
    (by
      intro j
      have he : (q:ℝ)-1 = ↑(q-1 : ℕ) := by rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
      rw [he,Real.rpow_natCast])
    (fun _ hL => lower_chart (R := T.realization) (by omega) hq (ht.taylor (by omega))
      U.shape_pos U.upper_pos hL)
  obtain ⟨b,M,hM,hcomp⟩ := compact_sharp (q := q) (by omega) P.realization.mesh.bounded hd Z.G
  refine ⟨Z.C,Z.G,Z.H,b,M,hM,hZ.subset.trans hI,?_⟩
  intro ell Λ ν hell hΛ hν
  have hn := admissibleGrading_gt_one q (by omega) .oneLessLipschitz ν ⟨hq,hν⟩
  obtain ⟨W,hW⟩ := oneLess_levels hq (charge_pos (ν := ν) Z.H hΛ) Z.H.rho_pos hν Z.first Z.gap
  obtain ⟨F,X,_,_,_,_,_,run,hfix⟩ := Z.make hell hΛ hn W hW
  exact finish J T (by omega) hb hcomp F X run hfix

end RitzPk.FitV8.Weak.History
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.SuppliedNormalized
open RitzPk.Completion.Geometry.PersistentCommonInput
open PersistentReference PersistentFixed SeedGrid Set MeasureTheory Filter
open scoped Classical ENNReal Distributions Topology

variable {n q k s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}
  {R : FixedRealization Ω} {seams : Set (E (n+1))} {G : PolynomialGeometryConstants}

open FaithfulLift NodalImage Twin
variable {P : BoundaryPresentation Ω q}

set_option maxHeartbeats 4200000 in
theorem Run_single_keep_lifts {T : ReconstructedBoundaryReference P}
    {I : Grid.InitialReservoir T.realization} (J : P.MixedJoins q)
    (hI : I.support ⊆ T.core) (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    {ω : ℝ → ℝ} (hq : 1 ≤ q)
    (U : Centered.LocatedGrid T I B k q ω)
    (G : PolynomialGeometryConstants) (m₀ : ℕ) (cost : graphCost (n+1) 2 ≤ G.transport)
    (lift : ∀ m : ℕ, m₀ ≤ m →
      ∀ S : RawSubdivision T.realization, RefShape S.mesh U.κ →
        2 * U.H.coarseLower * dyadic m ≤ S.mesh.maxDiameter →
        S.mesh.maxDiameter ≤ U.H.coarseUpper * dyadic m →
          ∃ Y : NodalImage.Stage S.realization q, Controlled J G B Y)
    (hd : 2 ≤ n+1) (rate : U.H.seed.SourceRate U.H.degreePositive U.H.catalogue) :
    ∃ Z : Run_PowerSupply hd T.realization T.core J.selected B q k ω, Z.C.support = I.support := by
  obtain ⟨s,g,hs,S⟩ := ready_exists U.H (Calibration.base_nonneg U.H)
    (max (max U.first m₀) (n+1+5))
  have hs0 : max U.first m₀ ≤ s := (le_max_left _ _).trans hs
  have hs1 : n+1+5 ≤ s := (le_max_right _ _).trans hs
  refine ⟨⟨U.A.structural,G,U.H,U.support.subset.trans hI,s,g,S.separated,?_⟩, U.support⟩
  intro ell Λ ν hell hΛ hν W hpaid
  have hr (j : ℕ) : s ≤ W.m j := W.ready.trans (W.m_mono (Nat.zero_le j))
  obtain ⟨X,sz,recX,hfol,_,hhost⟩ := U.place ((le_max_left _ _).trans hs0) S.separated W
  choose Y hY using fun j => lift (W.m j)
    (((le_max_right _ _).trans hs0).trans (hr j))
    (X.raw j) (sz.shape j) (sz.maximum j).1 (by
      linarith [(sz.maximum j).2,mul_pos U.H.coarseUpper_pos (dyadic_pos (W.m j))])
  have hu := U.support.subset.trans hI
  let Z := makeRun (T := T) (W := W) hd hu U.shape_pos X sz Y (fun j => (hY j).inside)
  obtain ⟨Q,hQ⟩ := comparison_on_run (G := G) (J := J) (T := T) (W := W)
    hd hΩ hb hu U.shape_pos cost X sz Y hY
  let A := Q.comparison hd hq (U.H.minimumClockGap_pos.trans_le S.separated)
  obtain ⟨L⟩ := Packets.exists_packets Z hd
  have hm : StrictMono W.m := strictMono_nat_of_lt_succ (fun i =>
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (U.H.minimumClockGap_pos.trans_le S.separated))
      (W.step i))
  obtain ⟨sep⟩ := Packets.centeredSeparated Z U.chart hΩ (fun j => hs1.trans (hr j)) hm.injective hhost
  refine ⟨_,L.read hb S sep X.separated rate A hell hΛ hν hpaid,rfl,rfl,rfl,rfl,rfl,
    ⟨I,X.raw,Y,U.support,recX,hfol,fun _ => rfl,fun _ => HEq.rfl,hQ⟩,?_⟩
  intro j x hx
  change (Q.chart j).home x = x
  rw [hQ j]
  exact fixes_core T (X.raw j) (Y j) hx

end RitzPk.Completion.Public.PolynomialHistory
namespace RitzPk.FitV8.Weak.History
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Geometry
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.NodalImage
open Set Completion.Public.PolynomialHistory.Twin
variable {n q : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
set_option maxHeartbeats 2600000 in
theorem top (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (hP : P.Holder 1)
    (J : P.MixedJoins q) (hne : (Ω : Set (E (n+1))).Nonempty) :
    ∃ (T : ReconstructedBoundaryReference P) (B : TopologicalSpace.Opens (E (n+1))),
      Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
        (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support ⊆ interior T.core ∧
        ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν → Result J T C G H hd b M ell Λ ν := by
  obtain ⟨T,ht⟩ := projected_top_volume hd hq P hP hne
  obtain ⟨I,hI⟩ := RegularLocalization.initial_inside (by omega) T.realization T.coreInterior T.coreInside
  have hs := hI.trans interior_subset
  have ha : T.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell) := by
    obtain ⟨x,hx⟩ := I.subdivision.mesh.interiorsNonempty I.cell
    have hx' : x ∈ I.support := interior_subset hx
    exact T.coreAffine _ ⟨x,I.subdivision.physical_subset I.cell hx',hs hx'⟩
  obtain ⟨B,hB,hb,hbuf⟩ := buffer_exists P.realization.mesh.bounded
  refine ⟨T,B,hB,hb,?_⟩
  intro k hk
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨U,rate⟩ := Centered.rated_grid (q := q) T I ha hd hB hk seed
    (fun t : ℝ => t^q) (Centered.local_grids (by omega) I)
  obtain ⟨G,m₀,cost,lift⟩ := uniform_lift (T := T) hd hq hP J
    (TaylorCharts.localEstimates (by omega) hq (ht.taylor hq)) hbuf U.shape_pos
    (mul_pos (by norm_num : (0:ℝ) < 2) U.H.coarseLower_pos) U.H.coarseUpper_pos
  obtain ⟨Z,hZ⟩ := Run_single_keep_lifts J hs hB hb hq U G m₀ cost lift hd rate
  obtain ⟨b,M,hM,hcomp⟩ := compact_sharp (q := q) (by omega) P.realization.mesh.bounded hd Z.G
  refine ⟨Z.C,Z.G,Z.H,b,M,hM,hZ.subset.trans hI,?_⟩
  intro ell Λ ν hell hΛ hν
  obtain ⟨W,hW,_⟩ := single_levels (charge_pos (ν := ν) Z.H hΛ) Z.H.rho_pos Z.H.rho_lt_one.le
    hν q Z.first Z.gap
  obtain ⟨F,X,_,_,_,_,_,run,hfix⟩ := Z.make hell hΛ hν W hW
  exact finish J T (by omega) hb hcomp F X run hfix

end RitzPk.FitV8.Weak.History
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Weak.History
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Geometry
open Completion.Public.PolynomialHistory
open Set
variable {n q : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

theorem continuous_or_holder (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (J : P.MixedJoins q)
    (hne : (Ω : Set (E (n+1))).Nonempty) :
    ∃ (R : ReconstructedBoundaryReference P) (B : TopologicalSpace.Opens (E (n+1))),
    Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
      (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support ⊆ interior R.core ∧
      ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ →
        ((FavorableLowerDensity (commonBoundaryModulus P) ∧ 1 < ν) ∨
          (∃ α : ℝ, P.Holder α ∧ AdmissibleGrading q (.holder α) ν) ∨
          AdmissibleGrading q .topContinuous ν) →
        Result J R C G H hd b M ell Λ ν := by
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists P.realization.mesh.bounded
  obtain ⟨Y,hY⟩ := core_catalogue hd hq P hne
  refine ⟨Y.T,B,hB,hb,?_⟩
  intro k hk
  obtain ⟨Z,hZ⟩ := Run_core_keep_supply hd hq J Y hB hb hbuf hk
  obtain ⟨b,M,hM,hcomp⟩ := compact_sharp hq P.realization.mesh.bounded hd Z.G
  refine ⟨Z.C,Z.G,Z.H,b,M,hM,hZ.subset.trans hY,?_⟩
  intro ell Λ ν hell hΛ h
  have ha := charge_pos (ν := ν) Z.H hΛ
  have done (hn : 1 < ν) (hw : ∃ W : Levels q
      (polynomialInterpolationError q (dilated Y.T.realization q 1)) Z.first Z.gap,
      W.Paid (charge Z.H Λ ν) ν Z.H.rho) : Result J Y.T Z.C Z.G Z.H hd b M ell Λ ν := by
    obtain ⟨W,hW⟩ := hw
    obtain ⟨F,X,_,_,_,_,_,run,hfix⟩ := Z.make hell hΛ hn W hW
    exact finish J Y.T hq hb hcomp F X run hfix
  rcases h with ⟨hgood,hν⟩ | ⟨α,hP,hα⟩ | hν
  · exact done hν (Y.transfer.favorable_volume_levels hq hgood zero_lt_one
      ha Z.H.rho_pos hν Z.first Z.gap)
  · exact done (admissibleGrading_gt_one q hq _ _ hα)
      (Y.transfer.holder_volume_levels hq hα.1 hα.2.1 hP zero_lt_one
        ha Z.H.rho_pos hα.2.2 Z.first Z.gap)
  · exact done (admissibleGrading_gt_one q hq _ _ hν)
      (continuous_levels Y.T.realization hν.1 Y.regular zero_lt_one
        ha Z.H.rho_pos hν.2 Z.first Z.gap)

end RitzPk.FitV8.Weak.History
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Weak.History
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Geometry
open Completion.Public.PolynomialHistory
open Set Presentation
variable {n q N : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

theorem pieces_top (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (D : Data Ω q N) (hD : D.Holder 1) (I : IncidentAt D q) :
    ∃ (P : BoundaryPresentation Ω q) (F : Refinement D P) (J : P.MixedJoins q),
      J.selected = D.β '' carrier I.pieces ∧ (∀ σ ∈ D.facets,
        face σ = ⋃ i, ⋃ (_ : (F.part i).σ = σ), (F.part i).label '' Refinement.refFace P i) ∧
    (∀ σ ∈ D.facets, D.β '' face σ = ⋃ i, ⋃ (_ : (F.part i).σ = σ), Refinement.physFace P i) ∧
    ∃ (T : ReconstructedBoundaryReference P) (B : TopologicalSpace.Opens (E (n+1))),
      Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
        (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support ⊆ interior T.core ∧
        ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν → Result J T C G H hd b M ell Λ ν := by
  obtain ⟨P,⟨F⟩,J,he⟩ := realize_at hd (by omega) D I
  refine ⟨P,F,J,he,fun σ hσ => F.cover_parameter (by omega) σ hσ,
    fun σ hσ => F.cover_physical (by omega) σ hσ,?_⟩
  exact top hd hq P (F.holder 1 one_pos hD) J D.nonempty

theorem pieces_lower (hd : 2 ≤ n+1) (hq : 2 ≤ q)
    (D : Data Ω (q-1) N) (hD : D.Holder 1) (I : IncidentAt D q) :
    ∃ (P : BoundaryPresentation Ω (q-1)) (F : Refinement D P) (J : P.MixedJoins q),
      J.selected = D.β '' carrier I.pieces ∧ (∀ σ ∈ D.facets,
        face σ = ⋃ i, ⋃ (_ : (F.part i).σ = σ), (F.part i).label '' Refinement.refFace P i) ∧
    (∀ σ ∈ D.facets, D.β '' face σ = ⋃ i, ⋃ (_ : (F.part i).σ = σ), Refinement.physFace P i) ∧
    ∃ (T : ReconstructedBoundaryReference P) (B : TopologicalSpace.Opens (E (n+1))),
      Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
        (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support ⊆ interior T.core ∧
        ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → (q:ℝ)/((q:ℝ)-1) < ν → Result J T C G H hd b M ell Λ ν := by
  obtain ⟨P,⟨F⟩,J,he⟩ := realize_at hd (by omega) D I
  refine ⟨P,F,J,he,fun σ hσ => F.cover_parameter (by omega) σ hσ,
    fun σ hσ => F.cover_physical (by omega) σ hσ,?_⟩
  exact lower hd hq P (F.holder 1 one_pos hD) J D.nonempty

theorem pieces_continuous_or_holder (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (D : Data Ω q N) (I : IncidentAt D q) :
    ∃ (P : BoundaryPresentation Ω q) (F : Refinement D P) (J : P.MixedJoins q),
      J.selected = D.β '' carrier I.pieces ∧ (∀ σ ∈ D.facets,
        face σ = ⋃ i, ⋃ (_ : (F.part i).σ = σ), (F.part i).label '' Refinement.refFace P i) ∧
    (∀ σ ∈ D.facets, D.β '' face σ = ⋃ i, ⋃ (_ : (F.part i).σ = σ), Refinement.physFace P i) ∧
    ∃ (R : ReconstructedBoundaryReference P) (B : TopologicalSpace.Opens (E (n+1))),
    Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
      (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support ⊆ interior R.core ∧
      ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ →
        ((FavorableLowerDensity D.modulus ∧ 1 < ν) ∨
          (∃ α : ℝ, D.Holder α ∧ AdmissibleGrading q (.holder α) ν) ∨
          AdmissibleGrading q .topContinuous ν) →
        Result J R C G H hd b M ell Λ ν := by
  obtain ⟨P,⟨F⟩,J,he⟩ := realize_at hd (by omega) D I
  refine ⟨P,F,J,he,fun σ hσ => F.cover_parameter (by omega) σ hσ,
    fun σ hσ => F.cover_physical (by omega) σ hσ,?_⟩
  obtain ⟨R,B,hB,hb,hs⟩ := continuous_or_holder hd hq P J D.nonempty
  refine ⟨R,B,hB,hb,?_⟩
  intro k hk
  obtain ⟨C,G,H,b,M,hM,hc,h⟩ := hs k hk
  refine ⟨C,G,H,b,M,hM,hc,?_⟩
  intro ell Λ ν hell hΛ hreq
  apply h ell Λ ν hell hΛ
  rcases hreq with ⟨hg,hn⟩ | ⟨α,hα,ha⟩ | hn
  · exact Or.inl ⟨F.favorable hg,hn⟩
  · exact Or.inr (Or.inl ⟨α,F.holder α ha.1 hα,ha⟩)
  · exact Or.inr (Or.inr hn)

end RitzPk.FitV8.Weak.History
end
