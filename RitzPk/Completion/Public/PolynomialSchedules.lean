import RitzPk.Completion.Public.PolynomialMaterial
import RitzPk.Completion.Public.PersistentHistoryData
import RitzPk.Completion.Core.RetainedHistoryFloor
import RitzPk.Completion.Public.PolynomialSharpDomains
import RitzPk.Completion.Core.BoundaryModulus
import RitzPk.Completion.Core.FavorableScales

/-! P09 favorable common scales, P10 persistent reference history, and
P11 controlled comparison-map correction. These branches are distinct:
a favorable-scale hypothesis does not select a pre-grading schedule or a
common input, and a corrected boundary comparison is not an isotropic
Ritz conjugacy or a new finite-element parameterization. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem favorable_density_iff_windows {q : ℕ} (P : BoundaryPresentation Ω q) :
    FavorableLowerDensity (commonBoundaryModulus P) ↔
      FavorablePowerWindows (commonBoundaryModulus P) := by
  exact favorable_density_iff_windows_of_monotone (commonBoundaryModulus_monotoneOn P)

/-- P09. The geometric producer is shared with the mixed class. The
favorable levels may be chosen after grading. No I05 or I06 conclusion
is claimed on this hypothesis. -/
theorem P09 (hd : 2 ≤ d) (q : ℕ) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (joins : P.MixedJoins q)
    (hgood : FavorableLowerDensity (commonBoundaryModulus P))
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ R : ReconstructedBoundaryReference P,
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        PolynomialStrong R.realization R.core joins.selected B q k hd ell .holderBelowOne := by
  exact favorable_polynomial_from_seed hd q hq P joins hgood hne
    (fun k hk => enclosedSeedExists d k hd hk)

theorem P10 (hd : 2 ≤ d) (q : ℕ) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (hP : P.RateClassM)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ joins : P.MixedJoins q, ∃ R : ReconstructedBoundaryReference P,
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ C : StructuralConstants d B, ∃ G : PolynomialGeometryConstants,
      ∃ H : PersistentHistoryConstants d k, C.support ⊆ R.core ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily B k hd .nonnegative C ell Λ ν,
      ∃ X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
        X.original = R.realization ∧ X.originalSeams = joins.selected ∧
        Nonempty (SharpPolynomialRates X G) ∧
        ∃ Y : PersistentPolynomialExtras X H, Nonempty (PersistentPowerClock Y) := by
  obtain ⟨joins⟩ := hP.2
  obtain ⟨U⟩ := PolynomialHistory.persistent_material_exists hd hq P hP.1 joins hne
    (fun k hk => enclosedSeedExists d k hd hk)
  obtain ⟨L⟩ := universalPolynomialClock_exists q hq _ U.subpower 1 zero_lt_one
  refine ⟨joins,U.R,U.B,U.contains,U.bounded,?_⟩
  intro k hk ell hell
  obtain ⟨Z⟩ := U.supplies k hk
  obtain ⟨start,gap,hs,S⟩ := PolynomialHistory.ready_exists Z.H Z.beta_nonneg Z.first
  refine ⟨Z.C,Z.G,Z.H,Z.support,?_⟩
  intro Λ ν hΛ hν
  have ha := PolynomialHistory.charge_pos (ν := ν) Z.H hΛ
  obtain ⟨W,hpaid,s,hs1,hsv,N,M,hM,hm,hr,hbirth⟩ :=
    PolynomialHistory.power_levels L U.subpower ha Z.H.rho_pos hν start gap
  obtain ⟨T,⟨A⟩⟩ := Z.produce hs S.separated W
  refine ⟨T.family S hd hell hΛ hν hpaid,A.extras S hd hell hΛ hν hpaid,rfl,rfl,
    ⟨A.rates S hd hell hΛ hν hpaid⟩,A.persistent S hd hell hΛ hν hpaid,⟨?_⟩⟩
  refine ⟨s,hs1,hsv,N,M,S.separated.trans hM,fun i => congrFun hm i,?_,hbirth⟩
  intro i
  change W.r i = Nat.ceil (s*(W.m i : ℝ))
  simpa only [Function.comp_apply,PolynomialHistory.shifted,sub_zero] using congrFun hr i

/-- The reparametrization is supplied quantitatively. Setwise seam
preservation alone is not an admission condition for P11. -/
structure ControlledSeamReparametrization (Θ : E d ≃ₜ E d) (S : Set (E d)) where
  map : E d ≃ₜ E d
  preserves : map '' S = S
  agrees : ∀ x ∈ S, map x = Θ x
  valueBound : ℝ
  valueBound_nonneg : 0 ≤ valueBound
  derivativeBound : ℝ
  derivativeBound_nonneg : 0 ≤ derivativeBound
  inverseBound : ℝ
  inverseBound_nonneg : 0 ≤ inverseBound
  displacement : ∀ x, dist (map x) x ≤ valueBound
  residualLipschitz : ∀ x y, dist (map x-x) (map y-y) ≤ derivativeBound*dist x y
  inverseLipschitz : ∀ x y, dist (map.symm x) (map.symm y) ≤ inverseBound*dist x y

namespace ControlledSeamReparametrization
variable {Θ : E d ≃ₜ E d} {S : Set (E d)}

def corrected (R : ControlledSeamReparametrization Θ S) : E d ≃ₜ E d :=
  R.map.symm.trans Θ

theorem corrected_fixes (R : ControlledSeamReparametrization Θ S) :
    ∀ x ∈ S, R.corrected x = x := by
  intro x hx
  have hx' : x ∈ R.map '' S := by rw [R.preserves]; exact hx
  obtain ⟨y, hy, hxy⟩ := hx'
  have hin : R.map.symm x ∈ S := by
    rw [← hxy, R.map.symm_apply_apply]; exact hy
  change Θ (R.map.symm x) = x
  rw [← R.agrees _ hin, R.map.apply_symm_apply]

theorem corrected_displacement (R : ControlledSeamReparametrization Θ S)
    (a : ℝ) (hΘ : ∀ x, dist (Θ x) x ≤ a) :
    ∀ x, dist (R.corrected x) x ≤ a + R.valueBound := by
  intro x
  let u := R.map.symm x
  have hu : R.map u = x := R.map.apply_symm_apply x
  change dist (Θ u) x ≤ _
  calc
    _ ≤ dist (Θ u) u + dist u x := dist_triangle _ _ _
    _ ≤ a + R.valueBound := add_le_add (hΘ u) (by
      rw [← hu, dist_comm]; exact R.displacement u)

theorem corrected_residual_lipschitz (R : ControlledSeamReparametrization Θ S)
    (b : ℝ) (hb : 0 ≤ b)
    (hΘ : ∀ x y, dist (Θ x-x) (Θ y-y) ≤ b*dist x y) :
    ∀ x y, dist (R.corrected x-x) (R.corrected y-y) ≤
      (b+R.derivativeBound)*R.inverseBound*dist x y := by
  intro x y
  let u := R.map.symm x
  let v := R.map.symm y
  have hu : R.map u = x := R.map.apply_symm_apply x
  have hv : R.map v = y := R.map.apply_symm_apply y
  have heq : dist (R.corrected x-x) (R.corrected y-y) =
      dist ((Θ u-u)-(R.map u-u)) ((Θ v-v)-(R.map v-v)) := by
    simp only [corrected, Homeomorph.trans_apply, u, v, hu, hv]
    congr 1 <;> abel
  rw [heq]
  calc
    _ ≤ dist (Θ u-u) (Θ v-v) + dist (R.map u-u) (R.map v-v) := dist_sub_sub_le _ _ _ _
    _ ≤ b*dist u v + R.derivativeBound*dist u v :=
      add_le_add (hΘ u v) (R.residualLipschitz u v)
    _ = (b+R.derivativeBound)*dist u v := by ring
    _ ≤ (b+R.derivativeBound)*(R.inverseBound*dist x y) :=
      mul_le_mul_of_nonneg_left (R.inverseLipschitz x y) (add_nonneg hb R.derivativeBound_nonneg)
    _ = _ := by ring

/-- If R preserves the actual domain, the corrected comparison has the
same actual image. The physical polynomial mesh is not modified. -/
theorem corrected_domain (R : ControlledSeamReparametrization Θ S)
    (hR : R.map '' (Ω : Set (E d)) = (Ω : Set (E d))) :
    R.corrected '' (Ω : Set (E d)) = Θ '' (Ω : Set (E d)) := by
  have hi : R.map.symm '' (Ω : Set (E d)) = (Ω : Set (E d)) := by
    rw [← hR, ← Set.image_comp]
    simpa only [Function.comp_def, R.map.symm_apply_apply, Set.image_id'] using hR.symm
  change (Θ ∘ R.map.symm) '' (Ω : Set (E d)) = _
  rw [Set.image_comp, hi]

end ControlledSeamReparametrization

theorem P11_comparison (Θ : E d ≃ₜ E d) (S : Set (E d))
    (R : ControlledSeamReparametrization Θ S)
    (a b : ℝ) (hb : 0 ≤ b)
    (hv : ∀ x, dist (Θ x) x ≤ a)
    (hl : ∀ x y, dist (Θ x-x) (Θ y-y) ≤ b*dist x y) :
    (∀ x ∈ S, R.corrected x = x) ∧
    (∀ x, dist (R.corrected x) x ≤ a+R.valueBound) ∧
    (∀ x y, dist (R.corrected x-x) (R.corrected y-y) ≤
      (b+R.derivativeBound)*R.inverseBound*dist x y) :=
  ⟨R.corrected_fixes, R.corrected_displacement a hv,
    R.corrected_residual_lipschitz b hb hl⟩

end RitzPk.Completion.Public
