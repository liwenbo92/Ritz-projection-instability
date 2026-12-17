import RitzPk.Completion.Public.TwinExactRun
import RitzPk.Completion.Geometry.Approximation
import RitzPk.Completion.Geometry.PersistentFixedApproximation

/-! Exact original-domain rows. The same countable address selector
is used as on the moving side. Its zero error budget simply chooses
levels for the fixed grid, with no approximation of the boundary. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentReference
open RitzPk.Completion.Geometry.PersistentFixed RitzPk.Completion.Geometry.PersistentFrozen
open Inputs SeedGrid NodalImage Set Filter MeasureTheory Metric
open scoped Classical Topology

variable {n k p q s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {P : BoundaryPresentation Ω p} {T : ReconstructedBoundaryReference P}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g} {κ : ℝ}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

/-- Upgrade the actual raw meshes using the original chart interpolation
theorem. Only degree positivity, shape and physical fineness enter it. -/
def exactFixed {C : StructuralConstants (n+1) Ω}
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (raw : ℕ → RawSubdivision R)
    (stage : ∀ j, F.stage j = PhysicalStage.mapped Ω (raw j).mesh)
    (trs : Adjacent k (fun j => (raw j).mesh))
    (hκ : 0 < κ) (shape : ∀ j, RefShape (raw j).mesh κ) (hk : 1 ≤ k) :
    FixedFamilyExtras R k hd C ell Λ ν F := by
  have hf : Tendsto (fun j => (raw j).mesh.maxDiameter) atTop (𝓝 0) := by
    have e : (fun j => (raw j).mesh.maxDiameter) = (fun j => (F.stage j).maximum) := by
      funext j
      rw [stage j] <;> rfl
    rw [e]
    exact F.maximumTendsToZero
  have happ : F.H01Approximation := by
    intro u ε hε
    filter_upwards [Geometry.PersistentFixed.allLater_H01Approximation
      (by omega : 0 < n+1) R raw hκ shape hf k hk u ε hε] with j hj
    obtain ⟨v,hv⟩ := hj
    refine ⟨⟨(show H01 Ω from v.val),?_⟩,hv⟩
    rw [RitzPk.Completion.PersistentFixed.ambientSpace_eq_of_mapped
      (F.inner j) (raw j).mesh (stage j)]
    exact v.property
  exact {
    mesh := fun j => (raw j).mesh
    stage := stage
    unchanged := fun j => (raw j).fixedRefinement
    referenceRefinement := trs.step
    approximation := happ
    gradientConvergence := Geometry.gradientConverges_of_H01Approximation F happ
    H01Convergence := Geometry.H01Converges_of_H01Approximation F R.mesh.bounded happ }

private theorem zero_modulus : SubpowerModulus (fun _ => 0) := by
  refine ⟨fun _ _ => le_rfl,?_,?_⟩
  · intro x hx y hy hxy
    exact le_rfl
  · intro α _ _
    refine ⟨1,zero_lt_one,?_⟩
    intro t ht _
    exact mul_nonneg zero_le_one (Real.rpow_nonneg ht.le α)

/-- Only the scalar interpolation field changes. Both level functions
remain literally the functions of the chosen row. -/
def exactLevels (W : Levels q err s g) : Levels 1 (fun _ => 0) s g where
  m := W.m
  r := W.r
  ready := W.ready
  before := W.before
  step := W.step
  dominates := W.dominates
  linear := W.linear
  interpolation := fun j => (pow_pos (dyadic_pos (W.m j)) 1).le

set_option maxHeartbeats 2200000 in
theorem exact_rows (hd : 2 ≤ n+1) (T : ReconstructedBoundaryReference P)
    (I : Grid.InitialReservoir T.realization)
    (U : LocatedGrid T I B k 1 (fun _ => 0)) (hell : 0 < ell) :
    ∃ C : StructuralConstants (n+1) Ω, C.support = I.support ∧
      C.signal = U.A.structural.signal ∧ C.growth = U.A.structural.growth ∧
      ∀ r : ℕ, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        Nonempty (ExactRow I k hd C ell Λ ν r) := by
  have hin : U.A.support ⊆ (Ω : Set (E (n+1))) := U.support.subset.trans I.support_inside
  refine ⟨(exactCalibration U.A hin).structural,U.support,rfl,rfl,?_⟩
  intro r Λ ν hΛ hν
  obtain ⟨K⟩ := universalPolynomialClock_exists 1 le_rfl (fun _ => 0) zero_modulus 1 zero_lt_one
  obtain ⟨s,g,hs,S⟩ := ready_exists U.H (Calibration.base_nonneg U.H) (max U.first (n+1+5))
  obtain ⟨t,L,hpay⟩ := direct_power_levels r K zero_modulus
    (charge_pos (ν := ν) U.H hΛ) U.H.rho_pos hν s g
  let W := exactLevels L.W
  have hpaid : W.Paid (charge U.H Λ ν) ν U.H.rho :=
    paid_row L hpay
  have high (j : ℕ) : n+1+5 ≤ W.m j :=
    ((le_max_right _ _).trans hs).trans (W.ready.trans (W.m_mono (Nat.zero_le j)))
  obtain ⟨X,sz,_,host⟩ := U.place ((le_max_left _ _).trans hs) S.separated W
  let Z := exactRun (T := T) (W := W) hin U.shape_pos X sz
  let F := (Z.history hd).family S hd hell hΛ hν hpaid
  refine ⟨{
    family := F
    fixed := exactFixed F X.raw (fun _ => rfl) X.transitions U.shape_pos sz.shape U.H.degreePositive
    chart := U.chart
    level := W.m
    high := high
    address_eq := ⟨t,L.exactLevel⟩
    V := fun j => localOpen (Z.patch j)
    contained := ?_
    probe := fun j => Classical.choice (probe_at Z S hd hell hΛ hν hpaid j) }⟩
  intro j x hx
  change x ∈ physicalSectionScale (X.patch j).center (dyadic (W.m j) * U.A.η) ''
    (U.H.seed.geometry.outer : Set (E (n+1))) at hx
  exact host j (Set.image_mono subset_closure hx)

end RitzPk.Completion.Public.PolynomialHistory.Twin
