import RitzPk.Completion.Public.RegularMovingRecursion
import RitzPk.Completion.Core.AllDegree

/-! A single dependent history gives the exact-domain physical family,
the old-modulus estimates, and optional uniform local chart estimates. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d k m j p : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
  {I : Grid.InitialReservoir R} {B : SiblingBank I k} {A : BirthBudget I B}

variable {P : ClosedFaces Ω m} {Q : Property d}
  {U : Grid.InitialReservoir P.realization} {W : SiblingBank U k}
  {G : BirthBudget U W} {D : Bounds G} {K : Buffer U}

def Extra {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν a b : ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (Q : Property d) (κ : ℝ) (Y : Stages R m F a b) : Prop :=
  (∀ j, NodalImage.RefShape (Y.mesh j) κ) ∧
  (∀ j i, ClosedCellBiLipschitz ((Y.mesh j).T i) (bound R)) ∧
  ∀ j i, Q κ ((Y.mesh j).T i).refCell ((Y.mesh j).T i).forward

set_option maxHeartbeats 3800000 in
theorem Setup.run (T : Setup P Q D K)
    (ell Λ ν : ℝ) (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ F : StrongFamily Ω k T.hd .nonnegative (D.costs K).structural ell Λ ν,
      ∃ Y : Stages P.realization m F (multiplier P T.cost) D.fraction,
        Extra Q D.κ Y := by
  obtain ⟨C⟩ := RitzPk.Completion.PersistentFixed.clock_exists (D.costs K) Λ ν hΛ hν T.start
  let X := T.stream C.level C.strictly_increasing (C.level_positive 0) C.level_ready
  let M := fun j => (X j).Y.V.mesh
  have h (j : ℕ) := D.measured K (X j).X (X j).Y
  let H : MovingHistory k (D.costs K) C.level := {
    mesh := M
    shape := fun j => (h j).2.1
    minimum := fun j => (h j).2.2.1
    maximum := fun j => (h j).2.2.2.1
    certificate := fun j => (X j).cert
    positive := fun j => (X j).positive
    energySquared := by
      intro j
      apply (X j).energy.trans
      change _ ≤ W.energy^2 * (dyadic (C.level j))^(d-2) * (W.normBase^2)^j
      rw [mul_pow,← pow_mul,Nat.mul_comm j 2,pow_mul]
      exact le_of_eq (by ring) }
  obtain ⟨F,hF⟩ := MovingHistory.strongFamily C H T.hd ell hell hΛ hν
  let Y : Stages P.realization m F (multiplier P T.cost) D.fraction := {
    mesh := M
    stage := hF
    compatible := fun j => ⟨(X j).Y.V.faceToFace,(X j).Y.V.compatible,(X j).Y.V.boundaryFitted⟩
    regular := fun j => (X j).Y.regular
    inverse := fun j => (X j).Y.inverse
    small := fun j => (H.maximum j).trans
      ((T.small _ (C.level_ready j)).trans (min_le_right _ _))
    chartBound := fun _ _ => bound P.realization
    chartBiLipschitz := fun j => (X j).Y.metric
    vertex := fun j i hi => ((X j).Y.incidence i hi).1
    size := fun j _ => (h j).2.2.2.2
    changeMap := fun j => (X j).Y.move
    start := (X 0).Y.initial
    step := T.step C.level C.strictly_increasing (C.level_positive 0) C.level_ready
    positive := multiplier_pos P T.cost_pos
    value := fun j => (X j).rate.value
    lip := fun j => (X j).rate.lip }
  exact ⟨F,Y,fun j => (h j).1,fun j => (X j).Y.metric,fun j => (X j).quality⟩

theorem stages_of_rule (hd : 2 ≤ d) (hm : 1 ≤ m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (rule : Rule P Q) (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧ ∃ C : StructuralConstants d Ω,
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ Y : Stages P.realization m F a b, Extra Q κ Y := by
  let I := Grid.initialReservoir (by omega : 0 < d) P.realization
  obtain ⟨seed⟩ := enclosedSeedExists d k hd hk
  obtain ⟨B,hB⟩ := mobile_exists hd hk I seed
  obtain ⟨A⟩ := birthBudget_exists (by omega) I B
  obtain ⟨D⟩ := bounds_exist (by omega) A
  obtain ⟨K⟩ := buffer_exists I
  obtain ⟨T⟩ := setup_exists hd hm reg hB rule D K
  exact ⟨multiplier P T.cost,D.fraction,D.κ,multiplier_pos P T.cost_pos,D.fraction_pos,
    D.hκ,(D.costs K).structural,fun ell hell Λ ν hΛ hν => T.run ell Λ ν hell hΛ hν⟩

def basic (d : ℕ) : Property d := fun _ _ _ => True

theorem basic_rule (P : ClosedFaces Ω m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1) : Rule P (basic d) where
  restrict := fun _ _ => trivial
  available := by
    intro κ hk
    refine ⟨κ,hk,?_⟩
    intro S hs hh hr
    obtain ⟨Z⟩ := P.project_at S reg hk hs hh le_rfl hr
    exact ⟨Z,fun _ => trivial⟩

end RitzPk.Completion.Public.RegularPhysical.Moving
