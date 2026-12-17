import RitzPk.EveryGrade
import RitzPk.MovingSteps
import RitzPk.ClosedSiblingHosts

/-! # Graded moving families with the chosen physical patches -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving.Direct
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference RitzPk.Completion.Geometry.PersistentFrozen
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d n k m j p : ℕ}
  {Ω : TopologicalSpace.Opens (E (n+1))} {P : ClosedFaces Ω m}
  {U : Grid.InitialReservoir P.realization} {W : SiblingBank U k}
  {G : BirthBudget U W} {D : Bounds G} {K : Buffer U} {Q : MappedCell (n+1) → Prop}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {I : S.CanonicalInputs hk}
  {A : Supply W I}

open NodalImage (normal)
open RitzPk.Completion.PersistentFixed (Clock)
variable {Λ ν ell : ℝ} {s : ℕ}

def costs (D : Bounds G) (K : Buffer U) (A : Supply W I) :
    RitzPk.Completion.PersistentFixed.Constants Ω where
  support := cthickening K.width U.support
  compact := K.compact
  inside := K.inside
  a := (D.costs K).a
  b := D.upper
  rho := W.rho
  beta := Copy.base I
  signal := I.signal * I.growth
  gamma := I.growth
  reaction := I.reaction
  shape := (D.costs K).shape
  energy := Copy.energy I A.upper
  a_pos := (D.costs K).a_pos
  a_le_one := (D.costs K).a_le_one
  b_pos := D.upper_pos
  rho_pos := W.rho_pos
  rho_lt_one := W.rho_lt_one
  beta_nonneg := Copy.base_nonneg I
  signal_pos := mul_pos I.signal_pos (one_pos.trans I.growth_gt_one)
  gamma_gt_one := I.growth_gt_one
  reaction_pos := I.reaction_pos
  shape_pos := (D.costs K).shape_pos
  energy_nonneg := Copy.energy_nonneg I A.hi

structure Locations (K : Buffer U) (A : Supply W I) (level : ℕ → ℕ) (M : ℕ → MappedMesh Ω) where
  patch : ∀ j, Copy I j (M j)
  lo : ∀ j, dyadic (level j) * A.lower ≤ (patch j).radius
  hi : ∀ j, (patch j).radius ≤ dyadic (level j) * A.upper
  separated : SeparatedHosts Ω (cthickening K.width U.support) (fun j => (patch j).body)

def Locations.normalize {M : ℕ → MappedMesh Ω} {level : ℕ → ℕ} (L : Locations K A level M) :
    Locations K A level (fun j => normal (M j)) where
  patch j := (L.patch j).normalize
  lo := L.lo
  hi := L.hi
  separated := L.separated

theorem Locations.history (C : Clock (costs D K A) Λ ν s) {M : ℕ → MappedMesh Ω}
    (L : Locations K A C.level M) (hd : 2 ≤ n+1) (hf : ∀ j, (M j).FaceToFace)
    (hshape : ∀ j, (M j).ShapeBound (D.costs K).shape)
    (hmin : ∀ j, (D.costs K).a * dyadic (C.level j) * W.rho^j ≤ (M j).minDiameter)
    (hmax : ∀ j, (M j).maxDiameter ≤ D.upper * dyadic (C.level j)) :
    ∃ H : MovingHistory k (costs D K A) C.level, H.mesh = M := by
  choose Z hl hw hs he using fun j => (L.patch j).certificate hd (hf j)
    (L.separated.inside j) K.inside A.hi (L.hi j)
  let V (j : ℕ) : SignedStageCertificate ((M j).pkStage k) (costs D K A).support
      ((costs D K A).signal * (costs D K A).gamma^j) (costs D K A).reaction := {
    input := (Z j).input
    support := (Z j).support
    unit := (Z j).unit
    dual := (Z j).dual
    signal_bound := by
      change I.signal*I.growth*I.growth^j ≤ _
      rw [mul_assoc,← pow_succ']
      exact (Z j).signal_bound
    allProbe := (Z j).allProbe }
  have hpos (j : ℕ) (x : E (n+1)) : 0 ≤ (V j).input x := by
    change 0 ≤ (Z j).input x
    rw [hw j x]
    exact I.positive _ _
  exact ⟨⟨M,hshape,hmin,hmax,V,hpos,he⟩,rfl⟩

set_option maxHeartbeats 3000000 in
theorem Start.run (T : Start P D K Q) (A : Supply W I)
    (C : Clock (costs D K A) Λ ν T.start)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ F : StrongFamily Ω k T.hd .nonnegative (costs D K A).structural ell Λ ν,
      ∃ Y : Stages P.realization m F (multiplier P T.cost) D.fraction,
        (∀ j, NodalImage.RefShape (Y.mesh j) D.κ) ∧
        (∀ j i, ClosedCellBiLipschitz ((Y.mesh j).T i) (bound P.realization)) ∧
        (∀ j i, Q ((Y.mesh j).T i)) ∧ EveryGrade Y.mesh Λ ν ∧
        Nonempty (Locations K A C.level Y.mesh) := by
  let X := T.stream A C.level C.strictly_increasing (C.level_positive 0) C.level_ready
  let M := fun j => (X j).Y.V.mesh
  have h (j : ℕ) := D.measured K (X j).X (X j).Y
  let L : Locations K A C.level M := {
    patch j := (X j).copy
    lo j := (X j).lo
    hi j := (X j).hi
    separated := movingSeparatedHosts U (by omega) C.level C.level_positive C.two_gap
      (fun j => (X j).Y.move.home T.hd) (fun j x _ => (X j).move x)
      (cthickening K.width U.support) (fun j => (X j).copy.body)
      (fun j => (X j).copy.compact) (fun j => (X j).inside) (fun j => (X j).image) }
  obtain ⟨H,hH⟩ := L.history C T.hd (fun j => (X j).Y.V.faceToFace)
    (fun j => (h j).2.1) (fun j => (h j).2.2.1) (fun j => (h j).2.2.2.1)
  obtain ⟨F,hF⟩ := MovingHistory.strongFamily C H T.hd ell hell hΛ hν
  rw [hH] at hF
  let Y : Stages P.realization m F (multiplier P T.cost) D.fraction := {
    mesh := M
    stage := hF
    compatible := fun j => ⟨(X j).Y.V.faceToFace,(X j).Y.V.compatible,(X j).Y.V.boundaryFitted⟩
    regular := fun j => (X j).Y.regular
    inverse := fun j => (X j).Y.inverse
    small := fun j => (h j).2.2.2.1.trans
      ((T.small _ (C.level_ready j)).trans (min_le_right _ _))
    chartBound := fun _ _ => bound P.realization
    chartBiLipschitz := fun j => (X j).Y.metric
    vertex := fun j i hi => ((X j).Y.incidence i hi).1
    size := fun j _ => (h j).2.2.2.2
    changeMap := fun j => (X j).Y.move
    start := (X 0).Y.initial
    step := T.step A C.level C.strictly_increasing (C.level_positive 0) C.level_ready
    positive := multiplier_pos P T.cost_pos
    value := fun j => (X j).rate.value
    lip := fun j => (X j).rate.lip }
  exact ⟨F,Y,fun j => (h j).1,fun j => (X j).Y.metric,fun j => (X j).quality,
    everyGrade_of_clock C hΛ hν (fun j => (h j).2.2.1) (fun j => (h j).2.2.2.1),⟨L⟩⟩

end RitzPk.Completion.Public.RegularPhysical.Moving.Direct
