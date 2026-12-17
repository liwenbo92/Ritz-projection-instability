import RitzPk.PresentationCoverage
import RitzPk.PolynomialSeriesSchedules

/-!
# Fixed boundary data and a table independent of the energy tolerance

The selected row is certified by its actual identity in the original
table, including the hidden dates between successive retained stages.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev Geometry.PersistentReference
open Inputs Set Filter MeasureTheory
open scoped Classical Distributions Topology ENNReal

variable {n q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R} {P : BoundaryPresentation Ω q}
  {hd : 2 ≤ n+1} {ell ε e : ℝ} {seams : Set (E (n+1))}

namespace Table
variable (L : Table I seams q hd B ell) (hd3 : 3 ≤ n+1) (he : 0 < e) (hB : Ω ≤ B)

set_option maxHeartbeats 2400000 in
theorem select_actual_row (r : ℕ) {Λ ν : ℝ} (hΛ : 0 < Λ)
    (hl : Λ ≤ demand (Nat.unpair r).2) (hn : slope (Nat.unpair r).2 ≤ ν) :
    let s := (Nat.unpair r).1
    ∃ Z : Chosen I seams q (s+1) hd hB (L.datum hd3 he).u
      (L.C s) (L.G s) (L.H s) ell Λ ν, Z.r = r ∧ Z.t = (Nat.unpair r).2 ∧ HEq Z.row (L.row r) := by
  let D := L.row r
  let U := L.datum hd3 he
  have hu : tsupport U.value ⊆ (L.C (Nat.unpair r).1).support :=
    (L.datum_support hd3 he).trans (L.support _).symm.subset
  obtain ⟨K,hK⟩ := L.signal_tail hd3 he hB r
  obtain ⟨m,hg,hm⟩ := ((thin_grade_eventually D.motion hΛ hl (slope_gt_one _) hn).and
    (eventually_ge_atTop K)).exists
  exact ⟨⟨r,(Nat.unpair r).2,D,hl,hn,m,hg,hK m hm,transported_common hB U hu D.motion D.sharp⟩,rfl,rfl,HEq.rfl⟩

def AllRows (L : Table I seams q hd B ell) (hB : Ω ≤ B) (hd3 : 3 ≤ n+1) : Prop :=
  ∀ ε : ℝ, ∀ hε : 0 < ε, ∃ U : CommonInput Ω ε,
    U.u = (L.datum hd3 (lt_min zero_lt_one hε)).u ∧
    ‖H01_gradient Ω U.u‖ < ε ∧ ‖H01_gradient Ω U.u‖^2 ≤ (min 1 ε)^2/9 ∧
    tsupport U.value ⊆ I.support ∧
    ∀ r : ℕ, ∀ Λ ν : ℝ, 0 < Λ → Λ ≤ demand (Nat.unpair r).2 →
      slope (Nat.unpair r).2 ≤ ν →
      let s := (Nat.unpair r).1
      ∃ Z : Chosen I seams q (s+1) hd hB U.u (L.C s) (L.G s) (L.H s) ell Λ ν,
        Z.r = r ∧ Z.t = (Nat.unpair r).2 ∧ HEq Z.row (L.row r)

theorem all_rows : AllRows L hB hd3 := by
  intro ε hε
  let e := min 1 ε
  have he : 0 < e := lt_min zero_lt_one hε
  let V := L.datum hd3 he
  have hv : ‖H01_gradient Ω V.u‖ < ε := by
    linarith [V.energy,show e ≤ ε from min_le_right _ _]
  have hs : ‖H01_gradient Ω V.u‖^2 ≤ e^2/9 := by
    have hh := pow_le_pow_left₀ (norm_nonneg (H01_gradient Ω V.u)) V.energy 2
    linarith
  let U : CommonInput Ω ε := { V with energy := hv.le }
  exact ⟨U,rfl,hv,hs,L.datum_support hd3 he,
    fun r _ _ hΛ hl hn => L.select_actual_row hd3 he hB r hΛ hl hn⟩

end Table

def PinnedHistory (P : BoundaryPresentation Ω q) (J : P.MixedJoins q) (hd3 : 3 ≤ n+1) : Prop :=
  ∃ B : TopologicalSpace.Opens (E (n+1)), ∃ hB : Ω ≤ B,
    Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∃ Y : ProjectedCatalogue (Nat.le_trans (by decide : 2 ≤ 3) hd3) P,
      ∀ ell : ℝ, 0 < ell → ∃ L : Table Y.I J.selected q (Nat.le_trans (by decide : 2 ≤ 3) hd3) B ell,
        L.AllRows hB hd3

theorem PinnedHistory.forget {J : P.MixedJoins q} {hd3 : 3 ≤ n+1}
    (h : PinnedHistory P J hd3) (hell : 0 < ell) (hε : 0 < ε) :
    SelectedHistory P J (Nat.le_trans (by decide : 2 ≤ 3) hd3) ell ε := by
  obtain ⟨B,hB,hb,Y,hL⟩ := h
  obtain ⟨L,hA⟩ := hL ell hell
  obtain ⟨U,_,hv,hs,hu,hrow⟩ := hA ε hε
  refine ⟨B,hB,hb,Y,U,hv,hs,hu,fun s => ⟨L.C s,L.G s,L.H s,L.support s,?_⟩⟩
  intro Λ ν hΛ hν
  obtain ⟨t,hl,hn⟩ := cofinal (Λ := Λ) hν
  have hx := Nat.unpair_pair s t
  have hle : Λ ≤ demand (Nat.unpair (Nat.pair s t)).2 := by rw [hx]; exact hl
  have hlt : slope (Nat.unpair (Nat.pair s t)).2 ≤ ν := by rw [hx]; exact hn
  obtain ⟨Z,_⟩ := hrow (Nat.pair s t) Λ ν hΛ hle hlt
  have hh : (Nat.unpair (Nat.pair s t)).1 = s := congrArg Prod.fst hx
  rw [← hh]
  exact ⟨Z⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin

namespace RitzPk
open RitzMain.Analysis.Sobolev Completion Completion.Public
open Completion.Public.PolynomialHistory Set Presentation
variable {n q N : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

theorem I05_pinned_history (hd3 : 3 ≤ n+1) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hP : P.HolderBelowOne) (J : P.MixedJoins q) (hne : (Ω : Set (E (n+1))).Nonempty) :
    Twin.PinnedHistory P J hd3 := by
  have hd : 2 ≤ n+1 := by omega
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists P.realization.mesh.bounded
  obtain ⟨Y⟩ := projected_catalogue hd hq P hne
  refine ⟨B,hB,hb,Y,?_⟩
  intro ell hell
  obtain ⟨L⟩ := Twin.table_exists hd hq J Y hP hB hb hbuf hell
  exact ⟨L,L.all_rows hd3 hB⟩

theorem I05_pinned_boundary (hd3 : 3 ≤ n+1) (hq : 1 ≤ q) (B : Data Ω q N)
    (hB : B.HolderBelowOne) (J : B.Joins q) :
    ∃ P : BoundaryPresentation Ω q, Nonempty (Refinement B P) ∧ P.HolderBelowOne ∧
      ∃ H : P.MixedJoins q, H.selected = B.β '' carrier J.pieces ∧ Twin.PinnedHistory P H hd3 := by
  obtain ⟨P,hF,hP,H,hH⟩ := realize_joins (by omega) hq B hB J
  exact ⟨P,hF,hP,H,hH,I05_pinned_history hd3 hq P hP H B.nonempty⟩

end RitzPk
