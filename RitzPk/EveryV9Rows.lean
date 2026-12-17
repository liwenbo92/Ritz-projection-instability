import RitzPk.MatchV9Main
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
variable (Good : ℕ → (E (n+1) ≃ₜ E (n+1)) → Prop)
set_option maxHeartbeats 4000000
theorem certified_rows (V : Target Ω q) (hd : 2 ≤ n+1) (hq : 0 < q) (hB : Ω ≤ B)
    (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hbuf : NodalImage.Buffer Ω B) (hell : 0 < ell)
    (valid : ∀ᶠ l in atTop, Good l (V.P l)) :
    ∃ (L : Roster V q hd B ell) (T : Plan (n+1)),
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε V.I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : SharedRow V q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (Twin.slope t) r (L.radius s) (L.bound s))
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.data.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      HEq D (L.row r) ∧ (Centered.Physical V.I (s+1) D.level D.level D.raw ∧ Centered.Exterior V.roots D.level D.raw) ∧ FitV8.FullLimits X (thinHistory D.data.history hg) ∧
      QualitativePolynomialRates X (L.G s) ∧
      (∀ j, X.globalHomeomorphism j = V.P (V.roots.offset + D.level (2*j+m))) ∧
      (∀ j, Good (V.roots.offset + D.level (2*j+m)) (X.globalHomeomorphism j)) ∧
      (∀ j, EqOn (X.globalHomeomorphism j) id (Metric.ball 0 (L.radius s))ᶜ) ∧
      (3 ≤ n+1 → FixedInputGrowth F (X.fixedInput u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = X.fixedInput u) := by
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
  have h₂ : Twin.slope (Nat.unpair r).2 ≤ ν := by rw [hr]; exact hn
  have h₃ : (Nat.unpair r).1 = s := congrArg Prod.fst hr
  rw [← h₃]
  let A := L.row r
  obtain ⟨m₀,hm₀⟩ := h r
  have mono : StrictMono A.level := by
    obtain ⟨a,ha⟩ := A.address_eq
    intro i j hij
    rw [ha,ha,siblingLevel,siblingLevel]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp valid
  obtain ⟨m,hg,hm,hN'⟩ := ((thin_grade_eventually A.data.motion hΛ h₁ (slope_gt_one _) h₂).and
    ((eventually_ge_atTop m₀).and (eventually_ge_atTop N))).exists
  refine ⟨r,_,A,m,hg,⟨increasing A.address_eq m,(L.H _).coarseLower_pos,
    (L.H _).coarseUpper_pos,fun j => hT r (2*j+m)⟩,HEq.rfl,A.recorded.full V.roots,FitV8.limits _ hb _,inherited A hg,
    fun j => (A.same_map _).trans (A.factor _),?_,fun j => A.exterior _,?_⟩
  · intro j
    change Good _ (A.data.motion.globalHomeomorphism (2*j+m))
    rw [A.same_map,A.factor]
    apply hN
    exact hN'.trans ((Nat.le_add_left m (2*j)).trans ((mono.id_le _).trans (Nat.le_add_left _ _)))
  intro hd3
  obtain ⟨U,eq,_,hs⟩ := hu hd3
  refine ⟨thin_growth hg _ (hm₀ m hm hd3),?_⟩
  intro j
  rw [← eq]
  exact FitV8.transport_fixed A.data.motion (2*j+m) (A.data.lip _) U.u U.value U.representation
    (hs.trans (L.support _).symm.subset)

def Certified (V : Target Ω q) (hd : 2 ≤ n+1) :=
  ∃ B : TopologicalSpace.Opens (E (n+1)), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∀ ell : ℝ, 0 < ell →
    ∃ (L : Roster V q hd B ell) (T : Plan (n+1)), Full Ω q T ∧
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε V.I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : SharedRow V q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (Twin.slope t) r (L.radius s) (L.bound s))
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.data.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      HEq D (L.row r) ∧ (Centered.Physical V.I (s+1) D.level D.level D.raw ∧ Centered.Exterior V.roots D.level D.raw) ∧ FitV8.FullLimits X (thinHistory D.data.history hg) ∧
      QualitativePolynomialRates X (L.G s) ∧
      (∀ j, X.globalHomeomorphism j = V.P (V.roots.offset + D.level (2*j+m))) ∧
      (∀ j, Good (V.roots.offset + D.level (2*j+m)) (X.globalHomeomorphism j)) ∧
      (∀ j, EqOn (X.globalHomeomorphism j) id (Metric.ball 0 (L.radius s))ᶜ) ∧
      (3 ≤ n+1 → FixedInputGrowth F (X.fixedInput u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = X.fixedInput u)

theorem certified (V : Target Ω q) (hd : 2 ≤ n+1) (hq : 0 < q)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1)))) (valid : ∀ᶠ l in atTop, Good l (V.P l)) : Certified Good V hd := by
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists hΩ
  refine ⟨B,hB,hb,?_⟩
  intro ell hell
  obtain ⟨L,T,h⟩ := certified_rows Good V hd hq hB hb hbuf hell valid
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

end RitzPk.FitV9.Tube.Fold.Match
end
