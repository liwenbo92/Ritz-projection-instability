import RitzPk.UnionV9Lipschitz
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open QualitativeFlow
structure Bank (V : Aligned Ω) (q : ℕ) (hd : 2 ≤ n+1)
    (B : TopologicalSpace.Opens (E (n+1))) (ell : ℝ) where
  C : ℕ → StructuralConstants (n+1) B
  G : ℕ → PolynomialGeometryConstants
  H : ∀ s : ℕ, PersistentHistoryConstants (n+1) (s+1)
  radius : ℕ → ℝ
  bound : ℕ → ℝ≥0
  support : ∀ s, (C s).support = V.I.support
  row : ∀ r : ℕ, let s := (Nat.unpair r).1
                  let t := (Nat.unpair r).2
                  Aligned.SharedRow V q (s+1) hd (C s) (G s) (H s) ell
                    (demand t) (slope t) r (radius s) (bound s)

def Bank.collect {V : Aligned Ω} (L : Bank V q hd B ell) : Centered.Gather V.I hd :=
  ⟨fun r => (L.row r).read⟩

theorem physical_bank (V : Aligned Ω) (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (buf : NodalImage.Buffer Ω B) (hell : 0 < ell) :
    ∃ (L : Bank V q hd B ell) (T : Plan (n+1)), ∀ r j,
      let D := L.row r
      let H := L.H (Nat.unpair r).1
      T (D.level j) = some ⟨(D.family.stage j).trial.D,D.data.motion.mesh j⟩ ∧
      H.coarseLower * dyadic (D.level j) ≤ (D.family.stage j).maximum ∧
      (D.family.stage j).maximum ≤ H.coarseUpper * dyadic (D.level j) := by
  let seed := fun s : ℕ => Classical.choice (enclosedSeedExists (n+1) (s+1) hd (by omega))
  choose r K G C H hs h using fun s : ℕ =>
    V.shared_rows hd hq hΩ hb buf (by omega : 1 ≤ s+1) (seed s) hell
  choose row hrow using fun i => h (Nat.unpair i).1 i _ _
    (demand_pos (Nat.unpair i).2) (slope_gt_one (Nat.unpair i).2)
  let L : Bank V q hd B ell := ⟨C,G,H,r,K,hs,row⟩
  obtain ⟨T,ht,_⟩ := schedule (n := n) (fun i => (row i).level) (fun i => (row i).address_eq)
    (fun i j => ⟨((row i).family.stage j).trial.D,(row i).data.motion.mesh j⟩)
  exact ⟨L,T,fun i j => ⟨ht i j,hrow i j⟩⟩

theorem signal {V : Aligned Ω} (L : Bank V q hd B ell) (he : 0 < ε) :
    ∃ u : H01 Ω, Common Ω ε V.I.support u ∧ ∀ r, ∃ p, ∀ m, p ≤ m →
      3 ≤ n+1 → ThinSignal (L.row r).family ((L.row r).data.motion.fixedInput u) m := by
  by_cases hd3 : 3 ≤ n+1
  · let V := L.collect.datum hd3 he
    have hv : ‖H01_gradient Ω V.u‖ < ε := by linarith [V.energy]
    let U : CommonInput Ω ε := { V with energy := hv.le }
    refine ⟨V.u,fun _ => ⟨U,rfl,hv,L.collect.datum_support hd3 he⟩,?_⟩
    intro r
    obtain ⟨p,hp⟩ := L.collect.signal_tail hd3 he r
    exact ⟨p,fun m hm _ => hp m hm⟩
  exact ⟨0,fun h => (hd3 h).elim,fun _ => ⟨0,fun _ _ h => (hd3 h).elim⟩⟩
end RitzPk.FitV9.Linked
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open QualitativeFlow
theorem inherited {V : Aligned Ω} {r t m : ℕ} (D : Aligned.SharedRow V q k hd C G H ell (demand t) (slope t) r b K)
    (grade : ThinGrade D.family Λ ν m) :
    QualitativePolynomialRates (thinExtras D.data.motion grade) G where
  chartRadius_eq := D.data.rate.chartRadius_eq
  chartSlope_eq := D.data.rate.chartSlope_eq
  normalized_eq := D.data.rate.normalized_eq
  transportBound_eq := D.data.rate.transportBound_eq
  displacement j := D.data.rate.displacement (2*j+m)
  boundary j := D.data.rate.boundary (2*j+m)
  closure j := D.data.rate.closure (2*j+m)
  higherForward l h h' j := D.data.rate.higherForward l h h' (2*j+m)
  inverseDerivatives l h h' j := D.data.rate.inverseDerivatives l h h' (2*j+m)

set_option maxHeartbeats 3500000 in
theorem lipschitz_schedule (hd : 2 ≤ n+1) (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E (n+1)))) :
    ∃ (V : Aligned Ω) (B : TopologicalSpace.Opens (E (n+1))),
    Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∀ q : ℕ, 1 ≤ q → ∀ ell : ℝ, 0 < ell →
    ∃ (L : Bank V q hd B ell) (T : Plan (n+1)),
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε V.I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : Aligned.SharedRow V q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (slope t) r (L.radius s) (L.bound s))
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.data.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      HEq D (L.row r) ∧ FitV8.FullLimits X (thinHistory D.data.history hg) ∧
      QualitativePolynomialRates X (L.G s) ∧
      (∀ j, EqOn (X.globalHomeomorphism j) id (Metric.ball 0 (L.radius s))ᶜ) ∧
      (3 ≤ n+1 → FixedInputGrowth F (X.fixedInput u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = X.fixedInput u) := by
  obtain ⟨P,Q,D,hD,hcore,ha,hzero,hpos⟩ := proxy_grid hd hΩ hne hLip
  obtain ⟨V⟩ := align hd P Q hD hcore ha hzero hpos
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists hΩ
  refine ⟨V,B,hB,hb,?_⟩
  intro q hq ell hell
  obtain ⟨L,T,hT⟩ := physical_bank V hd hq hB hb hbuf hell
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
  obtain ⟨m,hg,hm⟩ := ((thin_grade_eventually A.data.motion hΛ h₁ (slope_gt_one _) h₂).and
    (eventually_ge_atTop m₀)).exists
  refine ⟨r,_,A,m,hg,⟨increasing A.address_eq m,(L.H _).coarseLower_pos,
    (L.H _).coarseUpper_pos,fun j => hT r (2*j+m)⟩,HEq.rfl,FitV8.limits _ hb _,inherited A hg,
    fun j => A.exterior _,?_⟩
  intro hd3
  obtain ⟨U,eq,_,hs⟩ := hu hd3
  refine ⟨thin_growth hg _ (hm₀ m hm hd3),?_⟩
  intro j
  rw [← eq]
  exact FitV8.transport_fixed A.data.motion (2*j+m) (A.data.lip _) U.u U.value U.representation
    (hs.trans (L.support _).symm.subset)
end RitzPk.FitV9.Linked
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open QualitativeFlow Presentation Presentation.Refinement
variable {N : ℕ}
theorem lipschitz_total (hd : 2 ≤ n+1) (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E (n+1)))) :
    ∃ (V : Aligned Ω) (B : TopologicalSpace.Opens (E (n+1))),
    Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∀ q : ℕ, 1 ≤ q → ∀ ell : ℝ, 0 < ell →
    ∃ (L : Bank V q hd B ell) (T : Plan (n+1)), Full Ω q T ∧
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε V.I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : Aligned.SharedRow V q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (slope t) r (L.radius s) (L.bound s))
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.data.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      HEq D (L.row r) ∧ FitV8.FullLimits X (thinHistory D.data.history hg) ∧
      QualitativePolynomialRates X (L.G s) ∧
      (∀ j, EqOn (X.globalHomeomorphism j) id (Metric.ball 0 (L.radius s))ᶜ) ∧
      (3 ≤ n+1 → FixedInputGrowth F (X.fixedInput u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = X.fixedInput u) := by
  obtain ⟨V,B,hB,hb,h⟩ := lipschitz_schedule hd hΩ hne hLip
  refine ⟨V,B,hB,hb,?_⟩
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

end RitzPk.FitV9.Linked
end
