import RitzPk.MatchV9Rows
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Tube.Fold.Match
open RitzPk.FitV9.Linked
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
structure Roster (V : Target Ω q) (q : ℕ) (hd : 2 ≤ n+1)
    (B : TopologicalSpace.Opens (E (n+1))) (ell : ℝ) where
  C : ℕ → StructuralConstants (n+1) B
  G : ℕ → PolynomialGeometryConstants
  H : ∀ s : ℕ, PersistentHistoryConstants (n+1) (s+1)
  radius : ℕ → ℝ
  bound : ℕ → ℝ≥0
  support : ∀ s, (C s).support = V.I.support
  row : ∀ r : ℕ, let s := (Nat.unpair r).1
                  let t := (Nat.unpair r).2
                  SharedRow V q (s+1) hd (C s) (G s) (H s) ell
                    (demand t) (Twin.slope t) r (radius s) (bound s)

def Roster.collect {V : Target Ω q} (L : Roster V q hd B ell) : Centered.Gather V.I hd :=
  ⟨fun r => (L.row r).read⟩

theorem physical_bank (V : Target Ω q) (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (buf : NodalImage.Buffer Ω B) (hell : 0 < ell) :
    ∃ (L : Roster V q hd B ell) (T : Plan (n+1)), ∀ r j,
      let D := L.row r
      let H := L.H (Nat.unpair r).1
      T (D.level j) = some ⟨(D.family.stage j).trial.D,D.data.motion.mesh j⟩ ∧
      H.coarseLower * dyadic (D.level j) ≤ (D.family.stage j).maximum ∧
      (D.family.stage j).maximum ≤ H.coarseUpper * dyadic (D.level j) := by
  let seed := fun s : ℕ => Classical.choice (enclosedSeedExists (n+1) (s+1) hd (by omega))
  choose r K G C H hs h using fun s : ℕ =>
    shared_rows V hd hq hΩ hb buf (by omega : 1 ≤ s+1) (seed s) hell
  choose row hrow using fun i => h (Nat.unpair i).1 i _ _
    (demand_pos (Nat.unpair i).2) (slope_gt_one (Nat.unpair i).2)
  let L : Roster V q hd B ell := ⟨C,G,H,r,K,hs,row⟩
  obtain ⟨T,ht,_⟩ := schedule (n := n) (fun i => (row i).level) (fun i => (row i).address_eq)
    (fun i j => ⟨((row i).family.stage j).trial.D,(row i).data.motion.mesh j⟩)
  exact ⟨L,T,fun i j => ⟨ht i j,hrow i j⟩⟩

theorem signal {V : Target Ω q} (L : Roster V q hd B ell) (he : 0 < ε) :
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

theorem inherited {V : Target Ω q} {r t m : ℕ} (D : SharedRow V q k hd C G H ell (demand t) (Twin.slope t) r b K)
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
end RitzPk.FitV9.Tube.Fold.Match
end
