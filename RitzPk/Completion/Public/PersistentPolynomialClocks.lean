import RitzPk.Completion.Core.PolynomialCriticalClock
import RitzPk.Completion.Core.UniversalReferenceClock
import RitzPk.Completion.Public.PolynomialSchedules

/-! The universal subpower option for P10 and the true retained-history
budget.  The geometry clock precedes grading; the later linear coarse
clock pays the extra amplifier factor in the minimum.  It is not the
strict-power birth budget of the preferred P10 endpoint. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem PersistentPolynomialExtras.boundary_le_coarse
    {B : TopologicalSpace.Opens (E d)} {q k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
    {G : PersistentHistoryConstants d k} (Y : PersistentPolynomialExtras X G) (i : ℕ) :
    Y.boundaryScale i ≤ Y.coarseScale i := by
  rw [Y.boundary_eq,Y.coarse_eq]
  apply mul_le_mul_of_nonneg_left _ Y.scaleUnit_pos.le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : (Y.coarseLevel i : ℝ) ≤ Y.boundaryLevel i := by
    exact_mod_cast Y.coarseBeforeBoundary i
  linarith

theorem PersistentPolynomialExtras.minimum_ge_weak_history
    {B : TopologicalSpace.Opens (E d)} {q k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
    {G : PersistentHistoryConstants d k} (Y : PersistentPolynomialExtras X G) (J : ℕ) :
    G.minimumPrefactor*Y.boundaryScale J*G.rho^(J+1) ≤ (F.stage J).minimum := by
  have h := mul_le_mul_of_nonneg_left
    (retainedHistoryFloor_ge_weak Y.boundaryScale Y.coarseScale G.rho
      Y.boundaryScale_pos Y.boundary_le_coarse G.rho_pos.le G.rho_lt_one.le J)
    G.minimumPrefactor_pos.le
  calc
    _ ≤ G.minimumPrefactor*retainedHistoryFloor Y.boundaryScale Y.coarseScale G.rho J := by
      simpa only [mul_assoc] using h
    _ ≤ (F.stage J).minimum := Y.fullHistoryMinimum J

structure PersistentUniversalClock {B : TopologicalSpace.Opens (E d)}
    {q k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
    {G : PersistentHistoryConstants d k} (Y : PersistentPolynomialExtras X G)
    (K : UniversalReferenceClock X.original q) where
  (offset step : ℕ)
  separated : G.minimumClockGap ≤ step
  coarseFormula : ∀ J, Y.coarseLevel J = offset+step*(J+1)
  boundaryFormula : ∀ J, Y.boundaryLevel J = K.clock.level (Y.coarseLevel J)
  scaleUnit_eq : Y.scaleUnit = K.scaleUnit

namespace PersistentUniversalClock
variable {B : TopologicalSpace.Opens (E d)} {q k : ℕ} {hd : 2 ≤ d}
  {C : StructuralConstants d B} {ell Λ ν : ℝ}
  {F : StrongFamily B k hd .nonnegative C ell Λ ν}
  {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
  {G : PersistentHistoryConstants d k} {Y : PersistentPolynomialExtras X G}
  {K : UniversalReferenceClock X.original q} (U : PersistentUniversalClock Y K)

include U in
theorem coarse_cofinal : Tendsto Y.coarseLevel atTop atTop := by
  have hstep : 1 ≤ U.step := G.minimumClockGap_pos.trans_le U.separated
  apply Filter.tendsto_atTop.2
  intro N
  refine eventually_atTop.2 ⟨N,?_⟩
  intro J hJ
  rw [U.coarseFormula]
  have hmul : J+1 ≤ U.step*(J+1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (J+1) hstep
  omega

include U in
theorem excess_sublinear : Tendsto (fun J =>
    ((Y.boundaryLevel J-Y.coarseLevel J : ℕ) : ℝ)/((Y.coarseLevel J : ℝ)+1))
      atTop (𝓝 0) := by
  simpa only [U.boundaryFormula, Function.comp_def] using! K.clock.sublinear.comp U.coarse_cofinal

include U in
theorem geometry_error (J : ℕ) :
    polynomialInterpolationError q (fullVolumeModulus X.original q) (Y.boundaryScale J) ≤
      (Y.coarseScale J)^q := by
  simpa only [Y.boundary_eq,Y.coarse_eq,U.scaleUnit_eq,U.boundaryFormula,
    polynomialDyadicScale] using K.clock.errorBudget (Y.coarseLevel J)

theorem minimum (J : ℕ) : G.minimumPrefactor*Y.boundaryScale J*G.rho^(J+1) ≤
    (F.stage J).minimum := Y.minimum_ge_weak_history J

end PersistentUniversalClock

/-- P10's stronger preselected geometry option. The actual reference,
selected joins and universal subpower geometry clock precede k, ell and
grading. A later separated coarse clock pays rho^(J+1). The full retained
history, literal birth depths and actual reference subdivisions remain
part of the returned Y. -/
theorem P10_universal (hd : 2 ≤ d) (q : ℕ) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (hP : P.RateClassM)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ joins : P.MixedJoins q, ∃ R : ReconstructedBoundaryReference P,
    ∃ K : UniversalReferenceClock R.realization q,
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ C : StructuralConstants d B, ∃ G : PolynomialGeometryConstants,
      ∃ H : PersistentHistoryConstants d k, C.support ⊆ R.core ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily B k hd .nonnegative C ell Λ ν,
      ∃ X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
      ∃ hR : X.original = R.realization,
        X.originalSeams = joins.selected ∧ Nonempty (SharpPolynomialRates X G) ∧
        ∃ Y : PersistentPolynomialExtras X H,
          Nonempty (PersistentUniversalClock Y (hR.symm ▸ K)) := by
  obtain ⟨joins⟩ := hP.2
  obtain ⟨U⟩ := PolynomialHistory.persistent_material_exists hd hq P hP.1 joins hne
    (fun k hk => enclosedSeedExists d k hd hk)
  obtain ⟨L⟩ := universalPolynomialClock_exists q hq _ U.subpower 1 zero_lt_one
  refine ⟨joins,U.R,U.forgetDilation L,U.B,U.contains,U.bounded,?_⟩
  intro k hk ell hell
  obtain ⟨Z⟩ := U.supplies k hk
  obtain ⟨start,gap,hs,S⟩ := PolynomialHistory.ready_exists Z.H Z.beta_nonneg Z.first
  refine ⟨Z.C,Z.G,Z.H,Z.support,?_⟩
  intro Λ ν hΛ hν
  have ha := PolynomialHistory.charge_pos (ν := ν) Z.H hΛ
  obtain ⟨W,hpaid,N,M,hM,hm,hr⟩ :=
    PolynomialHistory.universal_levels L ha Z.H.rho_pos Z.H.rho_lt_one.le hν start gap
  obtain ⟨T,⟨A⟩⟩ := Z.produce hs S.separated W
  refine ⟨T.family S hd hell hΛ hν hpaid,A.extras S hd hell hΛ hν hpaid,rfl,rfl,
    ⟨A.rates S hd hell hΛ hν hpaid⟩,A.persistent S hd hell hΛ hν hpaid,⟨?_⟩⟩
  exact ⟨N,M,S.separated.trans hM,fun i => congrFun hm i,fun i => congrFun hr i,rfl⟩

end RitzPk.Completion.Public
