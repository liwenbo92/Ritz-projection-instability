import RitzPk.Completion.Public.TwinCatalogue
import RitzPk.Completion.Public.TwinThin
import RitzPk.Completion.Public.PolynomialCommonRow

/-!
# Select one row and then thin the whole moving family

There is no identification of transport with a Ritz conjugacy.
Pair against the actual full-space dual in the ambient domain. The
transport equality for the fixed input is a separate consequence of
support in the core and the residual Lipschitz estimate.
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

/-- The full chronology survives extraction. In particular cells
inserted at skipped dates can still control a retained minimum. -/
structure Chosen (I : Grid.InitialReservoir R) (seams : Set (E (n+1)))
    (q k : ℕ) (hd : 2 ≤ n+1) (hB : Ω ≤ B) (u : H01 Ω)
    (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
    (H : PersistentHistoryConstants (n+1) k) (ell Λ ν : ℝ) where
  (r t : ℕ)
  row : Row I seams q k hd C G H ell (demand t) (slope t) r
  harder : Λ ≤ demand t
  steeper : slope t ≤ ν
  offset : ℕ
  grade : ThinGrade row.family Λ ν offset
  signal : ThinSignal row.family (H01_inclusion hB u) offset
  transport : ∀ j, H01_inclusion (row.family.inner j) ((row.motion.transport j).map u) =
    H01_inclusion hB u

namespace Chosen
variable {k : ℕ} {hB : Ω ≤ B} {u : H01 Ω} {C : StructuralConstants (n+1) B}
    {G : PolynomialGeometryConstants} {H : PersistentHistoryConstants (n+1) k}
    {Λ ν : ℝ} (Z : Chosen I seams q k hd hB u C G H ell Λ ν)

def family := thinFamily Z.row.family Z.grade

def motion : MovingPolynomialExtras Ω B q k hd C ell Λ ν Z.family :=
  thinExtras Z.row.motion Z.grade

theorem growth : FixedInputGrowth Z.family (H01_inclusion hB u) :=
  thin_growth Z.grade _ Z.signal

def lifted : MovingReferenceHistory Z.motion := thinHistory Z.row.history Z.grade

theorem reference (j : ℕ) :
    Z.lifted.reference j = Z.row.persistent.reference (2*j+Z.offset) :=
  congrFun Z.row.sameReference (2*j+Z.offset)

theorem levels :
    ∃ b : ℕ, ∀ j : ℕ, Z.row.persistent.coarseLevel j = 2^(b+1)*(2*j+1) := by
  obtain ⟨t,ht⟩ := Z.row.address_eq
  exact ⟨retainedRow (fun _ => 0) Z.r t,fun j => (congrFun Z.row.coarse j).trans (ht j)⟩

theorem power :
    ∃ p : ℝ, 1 < p ∧ p < ν ∧
      Z.row.persistent.boundaryLevel = shifted p 0 ∘ Z.row.persistent.coarseLevel := by
  obtain ⟨p,hp,hp',hr⟩ := Z.row.strictPower
  exact ⟨p,hp,hp'.trans_le Z.steeper,by rw [Z.row.coarse]; exact hr⟩

/-- The underlying row contains every insertion from zero. The
minimum on the visible stage includes all of them through 2j+m. -/
theorem full_minimum (j : ℕ) :
    H.minimumPrefactor * retainedHistoryFloor Z.row.persistent.boundaryScale
      Z.row.persistent.coarseScale H.rho (2*j+Z.offset) ≤ (Z.family.stage j).minimum :=
  Z.row.persistent.fullHistoryMinimum (2*j+Z.offset)

theorem boundary_minimum (j : ℕ) :
    H.minimumPrefactor * Z.row.persistent.boundaryScale (2*j+Z.offset) ≤
      (Z.family.stage j).minimum := by
  have h := Z.full_minimum j
  rw [retainedHistoryFloor_eq_boundary _ _ _ Z.row.persistent.boundaryScale_pos Z.row.birth] at h
  exact h

theorem transported (j : ℕ) :
    H01_inclusion (Z.family.inner j) ((Z.motion.transport j).map u) = H01_inclusion hB u :=
  Z.transport (2*j+Z.offset)

end Chosen

namespace Table
variable (L : Table I seams q hd B ell) (hd3 : 3 ≤ n+1) (he : 0 < e) (hB : Ω ≤ B)

set_option maxHeartbeats 2100000 in
theorem select_row (r : ℕ) {Λ ν : ℝ} (hΛ : 0 < Λ)
    (hl : Λ ≤ demand (Nat.unpair r).2) (hn : slope (Nat.unpair r).2 ≤ ν) :
    let s := (Nat.unpair r).1
    Nonempty (Chosen I seams q (s+1) hd hB (L.datum hd3 he).u
      (L.C s) (L.G s) (L.H s) ell Λ ν) := by
  let D := L.row r
  let U := L.datum hd3 he
  have hu : tsupport U.value ⊆ (L.C (Nat.unpair r).1).support :=
    (L.datum_support hd3 he).trans (L.support _).symm.subset
  obtain ⟨K,hK⟩ := L.signal_tail hd3 he hB r
  obtain ⟨m,hg,hm⟩ := ((thin_grade_eventually D.motion hΛ hl (slope_gt_one _) hn).and
    (eventually_ge_atTop K)).exists
  exact ⟨⟨r,(Nat.unpair r).2,D,hl,hn,m,hg,hK m hm,transported_common hB U hu D.motion D.sharp⟩⟩

theorem select_degree (s : ℕ) (Λ ν : ℝ) (hΛ : 0 < Λ) (hν : 1 < ν) :
    Nonempty (Chosen I seams q (s+1) hd hB (L.datum hd3 he).u
      (L.C s) (L.G s) (L.H s) ell Λ ν) := by
  obtain ⟨t,hl,hn⟩ := cofinal (Λ := Λ) hν
  have h := L.select_row hd3 he hB (Nat.pair s t) (ν := ν) hΛ
  have hx := Nat.unpair_pair s t
  generalize Nat.unpair (Nat.pair s t) = x at hx h
  subst x
  exact h hl hn

end Table

/-- A strengthened I05 statement. All row sizes and the canonical
seed are fixed with the degree, before the two grading parameters. -/
def SelectedHistory (P : BoundaryPresentation Ω q) (J : P.MixedJoins q)
    (hd : 2 ≤ n+1) (ell ε : ℝ) : Prop :=
  ∃ B : TopologicalSpace.Opens (E (n+1)), ∃ hB : Ω ≤ B,
    Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∃ Y : ProjectedCatalogue hd P, ∃ U : CommonInput Ω ε,
      ‖H01_gradient Ω U.u‖ < ε ∧ ‖H01_gradient Ω U.u‖^2 ≤ (min 1 ε)^2/9 ∧
      tsupport U.value ⊆ Y.I.support ∧
      ∀ s : ℕ, ∃ C : StructuralConstants (n+1) B, ∃ G : PolynomialGeometryConstants,
      ∃ H : PersistentHistoryConstants (n+1) (s+1), C.support = Y.I.support ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        Nonempty (Chosen Y.I J.selected q (s+1) hd hB U.u C G H ell Λ ν)

theorem SelectedHistory.forget {J : P.MixedJoins q}
    (h : SelectedHistory P J hd ell ε) : SelectedPresentationInput q P J hd ell ε := by
  obtain ⟨B,hB,hb,Y,U,hv,hs,hu,hk⟩ := h
  refine ⟨B,hB,hb,Y.coreModel,⟨Y.T.boundary⟩,U,hv,hs,hu.trans Y.inside,?_⟩
  intro k hk'
  cases k with
  | zero => omega
  | succ s =>
    obtain ⟨C,G,H,hC,hD⟩ := hk s
    refine ⟨C.signal,C.growth,C.signal_pos,C.growth_gt_one,C,G,rfl,rfl,
      hu.trans hC.symm.subset,hC.subset.trans Y.inside,?_⟩
    intro Λ ν hΛ hν
    obtain ⟨Z⟩ := hD Λ ν hΛ hν
    exact ⟨Z.family,Z.growth,Z.motion,Z.row.original,Z.row.selected,
      ⟨thinRates Z.row.sharp Z.grade⟩,⟨Z.lifted⟩,Z.transported⟩

set_option maxHeartbeats 3100000 in
/-- I05 with selected original joins, strict smallness, the squared
budget, and a single common input chosen before k and both gradings. -/
theorem selected_from_table (hd3 : 3 ≤ n+1) (J : P.MixedJoins q)
    (Y : ProjectedCatalogue hd P) (hB : Ω ≤ B)
    (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (L : Table Y.I J.selected q hd B ell) (hε : 0 < ε) :
    SelectedHistory P J hd ell ε := by
  let e := min 1 ε
  have he : 0 < e := lt_min zero_lt_one hε
  let V := L.datum hd3 he
  have hv : ‖H01_gradient Ω V.u‖ < ε := by
    linarith [V.energy,show e ≤ ε from min_le_right _ _]
  have hs : ‖H01_gradient Ω V.u‖^2 ≤ e^2/9 := by
    have hh := pow_le_pow_left₀ (norm_nonneg (H01_gradient Ω V.u)) V.energy 2
    linarith
  let U : CommonInput Ω ε := { V with energy := hv.le }
  have hu : tsupport U.value ⊆ Y.I.support := L.datum_support hd3 he
  exact ⟨B,hB,hb,Y,U,hv,hs,hu,fun s =>
    ⟨L.C s,L.G s,L.H s,L.support s,L.select_degree hd3 he hB s⟩⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set
open PolynomialHistory

theorem I05_selected_history {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
    (hd3 : 3 ≤ n+1) (q : ℕ) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hP : P.HolderBelowOne) (J : P.MixedJoins q) (hne : (Ω : Set (E (n+1))).Nonempty)
    (ell ε : ℝ) (hell : 0 < ell) (hε : 0 < ε) :
    Twin.SelectedHistory P J (by omega) ell ε := by
  have hd : 2 ≤ n+1 := by omega
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists P.realization.mesh.bounded
  obtain ⟨Y⟩ := projected_catalogue hd hq P hne
  obtain ⟨L⟩ := Twin.table_exists hd hq J Y hP hB hb hbuf hell
  exact Twin.selected_from_table hd3 J Y hB hb L hε

/-- A single given presentation, for any legal selection of original
joins. Geometry degree q is fixed throughout. -/
theorem I05_selected {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
    (hd3 : 3 ≤ d) (q : ℕ) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hP : P.HolderBelowOne) (J : P.MixedJoins q) (hne : (Ω : Set (E d)).Nonempty)
    (ell ε : ℝ) (hell : 0 < ell) (hε : 0 < ε) :
    SelectedPresentationInput q P J (by omega) ell ε := by
  cases d with
  | zero => omega
  | succ n =>
    exact (I05_selected_history hd3 q hq P hP J hne ell ε hell hε).forget

end RitzPk.Completion.Public
