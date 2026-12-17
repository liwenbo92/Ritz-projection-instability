import RitzPk.Completion.Core.CanonicalInputs
import RitzPk.Completion.Core.PolynomialClockData
import RitzPk.Completion.Core.RetainedHistoryFloor

/-! The public persistent records have no dependence on domain producers. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology Classical
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Equivalence of entire legal spaces, with actual H01 composition in
both directions. This is stronger than only inclusion of coarse modes. -/
structure FullSpaceEquivalence {D D' : TopologicalSpace.Opens (E d)}
    (M : MappedMesh D) (M' : MappedMesh D') (k : ℕ) where
  forward : FullSpaceTransport M M' k
  backward : FullSpaceTransport M' M k
  leftInverse : backward.map.comp forward.map = ContinuousLinearMap.id ℝ (H01 D)
  rightInverse : forward.map.comp backward.map = ContinuousLinearMap.id ℝ (H01 D')
  physicalInverse : backward.forward = forward.inverse
  physicalForward : backward.inverse = forward.forward

structure PersistentHistoryConstants (d k : ℕ) where
  seed : EnclosedSeed d k
  degreePositive : 0 < k
  catalogue : seed.CanonicalInputs degreePositive
  rho : ℝ
  rho_eq : rho = catalogue.ratio^(2*catalogue.slope)
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  minimumPrefactor : ℝ
  minimumPrefactor_pos : 0 < minimumPrefactor
  creationLower : ℝ
  creationLower_pos : 0 < creationLower
  descendantLower : ℝ
  descendantLower_pos : 0 < descendantLower
  liftLower : ℝ
  liftLower_pos : 0 < liftLower
  minimumPrefactor_eq : minimumPrefactor = liftLower*descendantLower*creationLower
  coarseLower : ℝ
  coarseLower_pos : 0 < coarseLower
  coarseUpper : ℝ
  coarseUpper_pos : 0 < coarseUpper
  boundaryLower : ℝ
  boundaryLower_pos : 0 < boundaryLower
  boundaryUpper : ℝ
  boundaryUpper_pos : 0 < boundaryUpper
  minimumClockGap : ℕ
  minimumClockGap_pos : 0 < minimumClockGap

namespace PersistentHistoryConstants
variable {k : ℕ} (G : PersistentHistoryConstants d k)

/-- Source stage n starts at n=1. Return index i=0 is the first actual
creation, with logical depth i+1 and the catalogue's fixed literal
completed-tree depth. Neither clock is chosen independently of a mesh. -/
def creationTreeDepth (i : ℕ) : ℕ :=
  2*(G.catalogue.intercept+G.catalogue.slope*(i+1))

theorem creationMesh_eq (i : ℕ) :
    (G.catalogue.input (i+1)).mesh = G.seed.geometry.completedMesh (G.creationTreeDepth i) :=
  G.catalogue.actualMesh (i+1)
end PersistentHistoryConstants

/-- The actual complete newly inserted seed cells in the reference mesh
at creation. The completed tree includes the genuine cap and collar;
the whole-facet wrapper may add surrounding cells. -/
structure PersistentAmplifierBirth {k : ℕ} (M : MappedMesh Ω)
    (G : PersistentHistoryConstants d k) (i : ℕ) where
  placement : E d ≃ᵃ[ℝ] E d
  cell : simplicialTopCells
    (G.seed.geometry.completedMesh (G.creationTreeDepth i)).complex ↪ Fin M.n
  cellImage : ∀ t, placement '' simplicialTopCellHull
    (G.seed.geometry.completedMesh (G.creationTreeDepth i)).complex t = (M.T (cell t)).cell

structure PersistentPolynomialExtras {B : TopologicalSpace.Opens (E d)}
    {q k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (G : PersistentHistoryConstants d k) where
  reference : ℕ → MappedMesh Ω
  unchanged : ∀ J, FixedRefinement X.original (reference J)
  referenceNested : ∀ i j, i ≤ j → MappedSubdivision (fun _ : Fin (reference i).n => k) (reference i).T
    (fun _ : Fin (reference j).n => k) (reference j).T
  referenceParentSelf : ∀ J t, (referenceNested J J le_rfl).parent t = t
  referenceParentComp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l) t,
    (referenceNested i l (hij.trans hjl)).parent t =
      (referenceNested i j hij).parent ((referenceNested j l hjl).parent t)
  lift : ∀ J, FullSpaceEquivalence (reference J) (X.mesh J) k
  liftPhysical : ∀ J, (lift J).forward.forward = (X.transport J).forward
  liftPhysicalInverse : ∀ J, (lift J).forward.inverse = (X.transport J).inverse
  liftCocycle : ∀ i j (hij : i ≤ j),
    (X.interstage i j hij).map = (lift j).forward.map.comp (lift i).backward.map
  physicalCell : ∀ J, Fin (reference J).n ≃ Fin (X.mesh J).n
  physicalCellImage : ∀ J i, (X.transport J).forward '' ((reference J).T i).cell =
    ((X.mesh J).T (physicalCell J i)).cell
  physicalCellLower : ∀ J i, G.liftLower*Metric.diam ((reference J).T i).cell ≤
    Metric.diam ((X.mesh J).T (physicalCell J i)).cell
  coarseLevel : ℕ → ℕ
  boundaryLevel : ℕ → ℕ
  coarseMonotone : Monotone coarseLevel
  boundaryMonotone : Monotone boundaryLevel
  coarseBeforeBoundary : ∀ J, coarseLevel J ≤ boundaryLevel J
  coarseClockGap : ∀ J, G.minimumClockGap ≤ coarseLevel (J+1)-coarseLevel J
  incrementDomination : ∀ J, coarseLevel (J+1)-coarseLevel J ≤
    boundaryLevel (J+1)-boundaryLevel J
  excessMonotone : Monotone (fun J => boundaryLevel J-coarseLevel J)
  coarseScale : ℕ → ℝ
  boundaryScale : ℕ → ℝ
  scaleUnit : ℝ
  scaleUnit_pos : 0 < scaleUnit
  coarse_eq : ∀ J, coarseScale J = scaleUnit*(2 : ℝ)^(-(coarseLevel J : ℝ))
  boundary_eq : ∀ J, boundaryScale J = scaleUnit*(2 : ℝ)^(-(boundaryLevel J : ℝ))
  boundaryWitness : ∀ J, ∃ i : Fin (X.mesh J).n,
    (((X.mesh J).T i).cell ∩ frontier ((F.stage J).trial.D : Set (E d))).Nonempty
  actualBoundaryScale : ∀ J i,
    (((X.mesh J).T i).cell ∩ frontier ((F.stage J).trial.D : Set (E d))).Nonempty →
    G.boundaryLower*boundaryScale J ≤ Metric.diam ((X.mesh J).T i).cell ∧
      Metric.diam ((X.mesh J).T i).cell ≤ G.boundaryUpper*boundaryScale J
  actualMaximum : ∀ J,
    G.coarseLower*coarseScale J ≤ (F.stage J).maximum ∧
      (F.stage J).maximum ≤ G.coarseUpper*coarseScale J
  -- This is the active-cube interface trace, not delta_J in general.
  interfaceScale : ℕ → ℝ
  interfaceFirst : interfaceScale 0 = boundaryScale 0
  interfaceNext : ∀ J, interfaceScale (J+1) = coarseScale J *
    (2 : ℝ)^(-((boundaryLevel (J+1)-boundaryLevel J : ℕ) : ℝ))
  interfaceBounds : ∀ J, boundaryScale J ≤ interfaceScale J ∧ interfaceScale J ≤ coarseScale J
  birth : ∀ i, PersistentAmplifierBirth (reference i) G i
  birthCellLower : ∀ i t,
    G.creationLower*(coarseScale i*G.rho^(i+1)) ≤
      Metric.diam ((reference i).T ((birth i).cell t)).cell
  creationStage : ∀ J, Fin (reference J).n → Fin (J+1)
  creationAncestor : ∀ J t, Fin (reference (creationStage J t).val).n
  ancestorParent : ∀ J t, creationAncestor J t =
    (referenceNested (creationStage J t).val J
      (Nat.le_of_lt_succ (creationStage J t).isLt)).parent t
  actualBirthStage : ∀ i t, (creationStage i ((birth i).cell t)).val = i
  otherCreationLower : ∀ J t,
    creationAncestor J t ∉ range (birth (creationStage J t).val).cell →
    G.creationLower*boundaryScale (creationStage J t).val ≤
      Metric.diam ((reference (creationStage J t).val).T (creationAncestor J t)).cell
  -- Compare each descendant ONCE with its actual creation cell. There
  -- is no product of constants over successive refinement stages.
  descendantFromCreation : ∀ J t,
    G.descendantLower*(boundaryScale J/boundaryScale (creationStage J t).val)*
      Metric.diam ((reference (creationStage J t).val).T (creationAncestor J t)).cell ≤
        Metric.diam ((reference J).T t).cell
  fullHistoryMinimum : ∀ J, G.minimumPrefactor *
    retainedHistoryFloor boundaryScale coarseScale G.rho J ≤ (F.stage J).minimum

/-- The preferred strict-power clock. The first returned index is the
first creation, so the budget is required already at i=0. A late
initialization occurs before retaining any insertion. -/
structure PersistentPowerClock {B : TopologicalSpace.Opens (E d)}
    {q k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
    {G : PersistentHistoryConstants d k} (Y : PersistentPolynomialExtras X G) where
  slope : ℝ
  slope_gt_one : 1 < slope
  slope_lt_grading : slope < ν
  (offset step : ℕ)
  separated : G.minimumClockGap ≤ step
  coarseFormula : ∀ i, Y.coarseLevel i = offset+step*(i+1)
  boundaryFormula : ∀ i, Y.boundaryLevel i = Nat.ceil (slope*(Y.coarseLevel i : ℝ))
  creationBudget : ∀ i, Y.boundaryScale i ≤ Y.coarseScale i*G.rho^(i+1)

theorem PersistentPolynomialExtras.boundaryScale_pos
    {B : TopologicalSpace.Opens (E d)} {q k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
    {G : PersistentHistoryConstants d k} (Y : PersistentPolynomialExtras X G) (i : ℕ) :
    0 < Y.boundaryScale i := by
  rw [Y.boundary_eq]
  exact mul_pos Y.scaleUnit_pos (Real.rpow_pos_of_pos (by norm_num) _)

theorem PersistentPowerClock.minimum_ge_boundary
    {B : TopologicalSpace.Opens (E d)} {q k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
    {G : PersistentHistoryConstants d k} {Y : PersistentPolynomialExtras X G}
    (clock : PersistentPowerClock Y) (J : ℕ) :
    G.minimumPrefactor*Y.boundaryScale J ≤ (F.stage J).minimum := by
  have h := Y.fullHistoryMinimum J
  rw [retainedHistoryFloor_eq_boundary Y.boundaryScale Y.coarseScale G.rho
    Y.boundaryScale_pos clock.creationBudget] at h
  exact h

/-- Literal reference-space nesting follows from actual subdivisions.
It does not assert nesting of the moving physical domains or spaces. -/
theorem PersistentPolynomialExtras.reference_space_nested
    {B : TopologicalSpace.Opens (E d)} {q k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
    {G : PersistentHistoryConstants d k} (Y : PersistentPolynomialExtras X G) :
    ∀ i j, i ≤ j → ((Y.reference i).pkStage k).V ≤ ((Y.reference j).pkStage k).V := by
  intro i j hij
  exact (Y.referenceNested i j hij).fullSpace_le Ω

end RitzPk.Completion.Public
