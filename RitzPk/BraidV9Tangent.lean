import RitzPk.BraidV9Root
import RitzPk.TangentV9Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Tangent
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open NodalImage NodalImage.Tangent
theorem c1_roots (hd : 2 ≤ n+1) (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) (hC1 : HasOneSidedRegularBoundary (Ω : Set (E (n+1))) 1) :
    ∃ (R : FixedRealization Ω) (I : Grid.InitialReservoir R) (Z : Centered.Roots I) (B : TopologicalSpace.Opens (E (n+1))),
    Tube.Fold.History R Z.order ∧ Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∀ q : ℕ, 1 ≤ q → ∀ ell : ℝ, 0 < ell →
    ∃ (L : Bank I q hd B ell) (T : Plan (n+1)),
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : SharedRow I q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (slope t) r)
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.data.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      HEq D (L.row r) ∧ (Centered.Physical I (s+1) D.level D.level D.raw ∧ Centered.Exterior Z D.level D.raw) ∧ FitV8.FullLimits X (thinHistory D.data.history hg) ∧
      QualitativePolynomialRates X (L.G s) ∧
      X.originalSeams = ∅ ∧ SmallPosition X ∧ SmallNormals X ∧
      (∃ R : ℝ, ∀ j, ∃ W : E (n+1) ≃ₜ E (n+1), EqOn W id (Metric.ball 0 R)ᶜ ∧
        EqOn W (X.globalHomeomorphism j) (closure (Ω : Set (E (n+1)))) ∧
        EqOn W.symm (X.globalHomeomorphism j).symm (closure ((F.stage j).trial.D : Set (E (n+1)))) ∧
        W '' (Ω : Set (E (n+1))) = ((F.stage j).trial.D : Set (E (n+1))) ∧
        LipschitzWith 2 W ∧ LipschitzWith 2 W.symm ∧
        (∀ x, dist (W x) x ≤ (F.stage j).maximum) ∧
        (∀ x y, dist (W x-x) (W y-y) ≤ dist x y)) ∧
      (3 ≤ n+1 → FixedInputGrowth F (X.fixedInput u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = X.fixedInput u) := by
  obtain ⟨A⟩ := Geometry.P18.roughGauge_exists (by omega : 0 < n+1) hΩ hne
    (Geometry.P18.regular_lipschitz (Ω := Ω) (by decide : 1 ≤ 1) hC1)
  obtain ⟨Y⟩ := A.level_exists
  obtain ⟨P,⟨i,hi⟩,hreg,⟨joins,empty⟩,_⟩ := Y.regular_presentation hd (by decide : 1 ≤ 1) hΩ hne hC1
  obtain ⟨reservoir⟩ := reservoir_of_whole_cell P.realization.toRegularRealization.toFixedRealization i hi
  let T := unchangedVolume P reservoir
  have hc (t : Fin T.realization.mesh.n) (x : E (n+1)) (hx : x ∈ (T.realization.mesh.T t).refCell) :
      ContDiffAt ℝ 1 (T.realization.mesh.T t).forward x := by
    obtain ⟨D⟩ := hreg t
    have h : ContDiffAt ℝ (↑(1 : ℕ)) (T.realization.mesh.T t).forward x :=
      D.regular.contDiffAt (D.neighborhood_open.mem_nhds (D.contains hx))
    simpa only [Nat.cast_one] using h
  obtain ⟨B,hB,hb,hbuf⟩ := buffer_exists hΩ
  obtain ⟨I,hi,⟨Z⟩⟩ := RegularLocalization.root_inside (by omega) T.realization T.coreInterior T.coreInside
  have ha := T.coreAffine (I.subdivision.parent I.cell) (by
    obtain ⟨x,hx⟩ := I.subdivision.mesh.interiorsNonempty I.cell
    have hx' : x ∈ I.support := interior_subset hx
    exact ⟨x,I.subdivision.physical_subset I.cell hx',interior_subset (hi hx')⟩)
  refine ⟨T.realization,I,Z,B,Tube.Fold.history (by omega) Z.order,hB,hb,?_⟩
  intro q hq ell hell
  obtain ⟨L,T,hT⟩ := physical_bank joins empty T I hi ha hc hd hq hB hb hbuf hell
  refine ⟨L,T,?_⟩
  intro ε he
  obtain ⟨u,hu,h⟩ := signal L he
  refine ⟨u,hu,?_⟩
  intro s Λ ν hΛ hν
  obtain ⟨t,hl,hn⟩ := cofinal (Λ := Λ) hν
  let r := Nat.pair s t
  have hr : Nat.unpair r = (s,t) := Nat.unpair_pair s t
  have h₁ : Λ ≤ demand (Nat.unpair r).2 := by rw [hr]; exact hl
  have h₂ : slope (Nat.unpair r).2 ≤ ν := by rw [hr]; exact hn
  have h₃ : (Nat.unpair r).1 = s := congrArg Prod.fst hr
  rw [← h₃]
  let A := L.row r
  obtain ⟨m₀,hm₀⟩ := h r
  obtain ⟨radius,hclose⟩ := A.position
  obtain ⟨start,hstart⟩ := eventually_atTop.mp (hclose 1 zero_lt_one)
  obtain ⟨m,hg,hm,hmstart⟩ := ((thin_grade_eventually A.data.motion hΛ h₁ (slope_gt_one _) h₂).and
    ((eventually_ge_atTop m₀).and (eventually_ge_atTop start))).exists
  refine ⟨r,_,A,m,hg,⟨increasing A.address_eq m,(L.H _).coarseLower_pos,
    (L.H _).coarseUpper_pos,fun j => hT r (2*j+m)⟩,HEq.rfl,A.recorded.full Z,FitV8.limits _ hb _,inherited A hg,
    A.empty,?_,?_,?_,?_⟩
  · obtain ⟨R,hr⟩ := A.position
    exact ⟨R,fun ε he => (thin_cofinal m).eventually (hr ε he)⟩
  · exact fun ε he => (thin_cofinal m).eventually (A.normals ε he)
  · refine ⟨radius,?_⟩
    intro j
    obtain ⟨_,_,W,hout,hf,hi,hD,hW,hW',hv,hs⟩ := hstart (2*j+m) (by omega)
    exact ⟨W,hout,hf,hi,hD,hW,hW',fun x => (hv x).trans_eq (one_mul _),
      fun x y => (hs x y).trans_eq (one_mul _)⟩
  intro hd3
  obtain ⟨U,eq,_,hs⟩ := hu hd3
  refine ⟨thin_growth hg _ (hm₀ m hm hd3),?_⟩
  intro j
  rw [← eq]
  exact FitV8.transport_fixed A.data.motion (2*j+m) (A.data.lip _) U.u U.value U.representation
    (hs.trans (L.support _).symm.subset)
end RitzPk.FitV9.Tangent
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Tangent
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open NodalImage NodalImage.Tangent
variable {N : ℕ}
theorem c1_direct (hd : 2 ≤ n+1) (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) (hC1 : HasOneSidedRegularBoundary (Ω : Set (E (n+1))) 1) :
    ∃ (R : FixedRealization Ω) (I : Grid.InitialReservoir R) (Z : Centered.Roots I) (B : TopologicalSpace.Opens (E (n+1))),
    Tube.Fold.History R Z.order ∧ Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∀ q : ℕ, 1 ≤ q → ∀ ell : ℝ, 0 < ell →
    ∃ (L : Bank I q hd B ell) (T : Plan (n+1)), Full Ω q T ∧
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : SharedRow I q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (slope t) r)
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.data.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      HEq D (L.row r) ∧ (Centered.Physical I (s+1) D.level D.level D.raw ∧ Centered.Exterior Z D.level D.raw) ∧ FitV8.FullLimits X (thinHistory D.data.history hg) ∧
      QualitativePolynomialRates X (L.G s) ∧
      X.originalSeams = ∅ ∧ SmallPosition X ∧ SmallNormals X ∧
      (∃ R : ℝ, ∀ j, ∃ W : E (n+1) ≃ₜ E (n+1), EqOn W id (Metric.ball 0 R)ᶜ ∧
        EqOn W (X.globalHomeomorphism j) (closure (Ω : Set (E (n+1)))) ∧
        EqOn W.symm (X.globalHomeomorphism j).symm (closure ((F.stage j).trial.D : Set (E (n+1)))) ∧
        W '' (Ω : Set (E (n+1))) = ((F.stage j).trial.D : Set (E (n+1))) ∧
        LipschitzWith 2 W ∧ LipschitzWith 2 W.symm ∧
        (∀ x, dist (W x) x ≤ (F.stage j).maximum) ∧
        (∀ x y, dist (W x-x) (W y-y) ≤ dist x y)) ∧
      (3 ≤ n+1 → FixedInputGrowth F (X.fixedInput u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = X.fixedInput u) := by
  obtain ⟨R,I,Z,B,hz,hB,hb,h⟩ := c1_roots hd hΩ hne hC1
  refine ⟨R,I,Z,B,hz,hB,hb,?_⟩
  intro q hq ell hell
  obtain ⟨L,T,h⟩ := h q hq ell hell
  obtain ⟨u,_,win⟩ := h 1 zero_lt_one
  obtain ⟨_,_,D,_,_,hf,_⟩ := win 0 1 2 zero_lt_one one_lt_two
  obtain ⟨U,hU,hp,_⟩ := totalize D.address_eq hf
  refine ⟨L,U,hU,?_⟩
  intro ε he
  obtain ⟨v,hv,hv'⟩ := h ε he
  refine ⟨v,hv,?_⟩
  intro s Λ ν hΛ hν
  obtain ⟨r,t,D,m,hg,ht,rest⟩ := hv' s Λ ν hΛ hν
  exact ⟨r,t,D,m,hg,ht.transfer hp,rest⟩

end RitzPk.FitV9.Tangent
end
