import RitzPk.FitV8Local
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev Geometry.PersistentReference
open Inputs Set Filter MeasureTheory
open scoped Classical Distributions Topology ENNReal

variable {n q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R} {P : BoundaryPresentation Ω q}
  {hd : 2 ≤ n+1} {ell ε e : ℝ} {seams : Set (E (n+1))}

def Cut (Ω : TopologicalSpace.Opens (E (n+1))) (q : ℕ) (hd : 2 ≤ n+1)
    (G : PolynomialGeometryConstants) (b M : ℝ) : Prop :=
  ∀ {B : TopologicalSpace.Opens (E (n+1))} {k : ℕ} {C : StructuralConstants (n+1) B}
    {ell Λ ν : ℝ} {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F),
    SharpPolynomialRates X G → ∀ᶠ j in atTop, FitV8.CompactStage X b M j

def Wins {k : ℕ} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
    {H : PersistentHistoryConstants (n+1) k} {Λ ν : ℝ} {hB : Ω ≤ B} {u : H01 Ω}
    (J : P.MixedJoins q) (U : Set (E (n+1))) (b M : ℝ)
    (Z : Chosen I seams q k hd hB u C G H ell Λ ν) : Prop :=
  LocalRow Z.row U ∧ FitV8.FullLimits Z.motion Z.lifted ∧
  Nonempty (SharpPolynomialRates Z.motion G) ∧
  FixedInputGrowth Z.family (H01_inclusion hB u) ∧
  (∀ j, H01_inclusion (Z.family.inner j) ((Z.motion.transport j).map u) = H01_inclusion hB u) ∧
  (∀ j, H.minimumPrefactor * retainedHistoryFloor Z.row.persistent.boundaryScale
    Z.row.persistent.coarseScale H.rho (2*j+Z.offset) ≤ (Z.family.stage j).minimum) ∧
  ∀ j, FitV8.TargetNormals J Z.motion G j ∧ FitV8.CompactStage Z.motion b M j

namespace Table
variable (L : Table I seams q hd B ell) (hd3 : 3 ≤ n+1) (he : 0 < e) (hB : Ω ≤ B)

set_option maxHeartbeats 2400000 in
theorem select_local_row (hq : 1 ≤ q) (J : P.MixedJoins q) (hs : seams = J.selected) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (r : ℕ) {Λ ν b M : ℝ} {U : Set (E (n+1))}
    (hu' : LocalRow (L.row r) U)
    (ht : Cut Ω q hd (L.G (Nat.unpair r).1) b M) (hΛ : 0 < Λ)
    (hl : Λ ≤ demand (Nat.unpair r).2) (hn : slope (Nat.unpair r).2 ≤ ν) :
    let s := (Nat.unpair r).1
    ∃ Z : Chosen I seams q (s+1) hd hB (L.datum hd3 he).u
      (L.C s) (L.G s) (L.H s) ell Λ ν, Z.r = r ∧ Z.t = (Nat.unpair r).2 ∧ HEq Z.row (L.row r) ∧
      Wins J U b M Z := by
  let D := L.row r
  let U := L.datum hd3 he
  have hu : tsupport U.value ⊆ (L.C (Nat.unpair r).1).support :=
    (L.datum_support hd3 he).trans (L.support _).symm.subset
  obtain ⟨K,hK⟩ := L.signal_tail hd3 he hB r
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((FitV8.nearest_component hq J D.motion (D.selected.trans hs) D.sharp).and (ht D.motion D.sharp))
  obtain ⟨m,hg,hm,hmm⟩ := ((thin_grade_eventually D.motion hΛ hl (slope_gt_one _) hn).and
    ((eventually_ge_atTop K).and (eventually_ge_atTop N))).exists
  refine ⟨⟨r,(Nat.unpair r).2,D,hl,hn,m,hg,hK m hm,transported_common hB U hu D.motion D.sharp⟩,rfl,rfl,HEq.rfl,
    hu',FitV8.limits _ hb _,⟨thinRates D.sharp hg⟩,Chosen.growth _,Chosen.transported _,Chosen.full_minimum _,?_⟩
  intro j
  exact hN (2*j+m) (by omega)

end Table

def Joint (hd : 2 ≤ n+1) (_hd3 : 3 ≤ n+1) (J : P.MixedJoins q)
    (Y : ProjectedCatalogue hd P) (hB : Ω ≤ B) (ell : ℝ) : Prop :=
  ∃ (L : Table Y.I J.selected q hd B ell) (b M : ℕ → ℝ),
    (∀ s, 0 < M s) ∧ (∀ r, LocalRow (L.row r) Y.T.core) ∧
    ∀ ε : ℝ, 0 < ε → ∃ U : CommonInput Ω ε,
      ‖H01_gradient Ω U.u‖ < ε ∧ tsupport U.value ⊆ Y.I.support ∧
      (∀ x, U.value x = ∑' i, weight i * (L.row (Nat.unpair i).1).family.source (L.collect.time ε i) x) ∧
      ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
        ∃ Z : Chosen Y.I J.selected q (s+1) hd hB U.u (L.C s) (L.G s) (L.H s) ell Λ ν,
          Wins J Y.T.core (b s) (M s) Z

theorem joint (hq : 1 ≤ q) (hd3 : 3 ≤ n+1) (J : P.MixedJoins q)
    (Y : ProjectedCatalogue hd P) (hP : P.HolderBelowOne) (hB : Ω ≤ B)
    (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hbuf : NodalImage.Buffer Ω B) (hell : 0 < ell) :
    Joint hd hd3 J Y hB ell := by
  obtain ⟨L,hL⟩ := loc_table_exists hd hq J Y hP hB hb hbuf hell
  have h (s : ℕ) : ∃ b M : ℝ, 0 < M ∧ Cut Ω q hd (L.G s) b M :=
    FitV8.compact_sharp hq P.realization.mesh.bounded hd (L.G s)
  choose b M hM ht using h
  refine ⟨L,b,M,hM,hL,?_⟩
  intro ε he
  let V := L.datum hd3 he
  have hv : ‖H01_gradient Ω V.u‖ < ε := by linarith [V.energy]
  let U : CommonInput Ω ε := { V with energy := hv.le }
  refine ⟨U,hv,L.datum_support hd3 he,?_,?_⟩
  · intro x
    apply tsum_congr
    intro i
    exact congrArg (weight i * ·) ((hL (Nat.unpair i).1).2.2 (L.collect.time ε i) x).symm
  intro s Λ ν hΛ hν
  obtain ⟨t,hl,hn⟩ := cofinal (Λ := Λ) hν
  have hx := Nat.unpair_pair s t
  have hle : Λ ≤ demand (Nat.unpair (Nat.pair s t)).2 := by rw [hx]; exact hl
  have hlt : slope (Nat.unpair (Nat.pair s t)).2 ≤ ν := by rw [hx]; exact hn
  have hh : (Nat.unpair (Nat.pair s t)).1 = s := congrArg Prod.fst hx
  rw [← hh]
  obtain ⟨Z,_,_,_,hZ⟩ := L.select_local_row hd3 he hB hq J rfl hb (Nat.pair s t)
    (hL _) (ht _) hΛ hle hlt
  exact ⟨Z,hZ⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin
