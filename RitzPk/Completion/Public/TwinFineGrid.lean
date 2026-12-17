import RitzPk.Completion.Public.TwinMetrics
import RitzPk.Completion.Public.PolynomialLowerConstruction
import RitzPk.Completion.Public.PolynomialCoreReservoir
import RitzPk.Completion.Core.CanonicalProduction

/-! The two-scale reference producer needed for lower regularity. The
only extra geometry required here is a uniform one-step rule at a
single active simplex. The calibration precedes the choice of clocks. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open FaithfulLift
variable {p q : ℕ} {P : BoundaryPresentation Ω p}

structure LocatedGrid (T : ReconstructedBoundaryReference P)
    (I : Grid.InitialReservoir T.realization) (B : TopologicalSpace.Opens (E (n+1))) (k q : ℕ) (err : ℝ → ℝ) where
  H : PersistentHistoryConstants (n+1) k
  A : Calibration H B
  support : A.support = I.support
  chart : Chart I
  κ : ℝ
  up : ℝ
  shape_pos : 0 < κ
  upper_pos : 0 < up
  first : ℕ
  place : ∀ {s g : ℕ}, first ≤ s → H.minimumClockGap ≤ g → ∀ W : Levels q err s g,
    ∃ X : SeedGrid.ReferenceRun T.realization A W.m W.r,
      NodalImage.Sizes (T := T) (W := W) X κ ∧ (∀ j, NodalImage.FineCurved (X.raw j).mesh up (dyadic (W.r j))) ∧
        ∀ j, physicalSectionScale (X.patch j).center (dyadic (W.m j) * A.η) ''
          closure (H.seed.geometry.outer : Set (E (n+1))) ⊆ hostAt chart (W.m j)

/- The scalar comparison enters once, when choosing each physical stage.
The raw run, ledger, patch, and separation are never chosen again. -/
set_option maxHeartbeats 2400000 in
theorem located_grid (T : ReconstructedBoundaryReference P)
    (I : Grid.InitialReservoir T.realization)
    (ha : T.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (hd : 2 ≤ n+1) (hΩ : Ω ≤ B) (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k)
    (err : ℝ → ℝ) (grids : Nonempty (LocalGrids I)) :
    Nonempty (LocatedGrid T I B k q err) := by
  obtain ⟨K⟩ := seed.canonicalInputs hk hd
  have hi : I.support ⊆ (B : Set (E (n+1))) := I.support_inside.trans hΩ
  obtain ⟨G⟩ := grids
  obtain ⟨D⟩ := bank_exists I ha K
  obtain ⟨U⟩ := prices_exist D G
  obtain ⟨κ,hκ,hshape⟩ := U.uniform_shapes
  let L := FixedChart.commonChartBound T.realization
  have hL : 0 < L := FixedChart.commonChartBound_pos T.realization
  let lo := U.rates.creation
  let up := U.upper
  have hlo : 0 < lo := U.rates.creation_pos
  have hup : 0 < up := U.upper_pos
  let c : Parameters := {
    liftLower := 1/2
    shape := 2*(2*L)^2*κ
    coarseLower := lo/2
    coarseUpper := 2*up
    boundaryLower := lo/2
    boundaryUpper := 2*up
    liftLower_pos := by norm_num
    shape_pos := by positivity
    coarseLower_pos := half_pos hlo
    coarseUpper_pos := by positivity
    boundaryLower_pos := half_pos hlo
    boundaryUpper_pos := by positivity
    minimumClockGap := G.gap
    minimumClockGap_pos := G.gap_pos }
  refine ⟨{
    H := U.rates.bounds.constants c
    A := U.rates.bounds.calibration I hi c
    support := rfl
    chart := D.chart
    κ := κ
    up := L * up
    shape_pos := hκ
    upper_pos := mul_pos hL hup
    first := G.gap
    place := ?_ }⟩
  intro s g hs hg W
  let X := U.run hi c W hs hg
  let Y := fun j => (U.stream hi c W hs hg j).toCursor
  refine ⟨X,⟨rfl,rfl,fun j => hshape (Y j),?_,?_⟩,fun j => (Y j).fine,U.run_inside hi c W hs hg⟩
  · intro j
    change 2*(lo/2)*dyadic (W.m j) ≤ _ ∧ _ ≤ 2*up*dyadic (W.m j)
    rw [show 2*(lo/2) = lo by ring,mul_assoc 2 up]
    exact ⟨(Y j).max_lower,mul_le_mul_of_nonneg_left (Y j).max_upper (by norm_num)⟩
  · intro j t ht
    change 2*(lo/2)*dyadic (W.r j) ≤ _ ∧ _ ≤ 2*up*dyadic (W.r j)
    rw [show 2*(lo/2) = lo by ring,mul_assoc 2 up]
    exact ⟨((Y j).boundary t ht).1,mul_le_mul_of_nonneg_left ((Y j).boundary t ht).2 (by norm_num)⟩

set_option maxHeartbeats 2400000 in
theorem fine_grid (T : ReconstructedBoundaryReference P) (hd : 2 ≤ n+1)
    (hΩ : Ω ≤ B) (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) (err : ℝ → ℝ)
    (grids : ∀ I : Grid.InitialReservoir T.realization, Nonempty (LocalGrids I)) :
    Nonempty (NodalImage.FineGrid T B k q err) := by
  obtain ⟨I,hI,ha⟩ := core_reservoir (by omega) T
  obtain ⟨U⟩ := located_grid (q := q) T I ha hd hΩ hk seed err (grids I)
  refine ⟨{
    H := U.H, A := U.A, support := U.support.subset.trans hI,
    κ := U.κ, up := U.up, shape_pos := U.shape_pos, upper_pos := U.upper_pos,
    first := U.first, place := ?_ }⟩
  intro s g hs hg W
  obtain ⟨X,hX,hf,_⟩ := U.place hs hg W
  exact ⟨X,hX,hf⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin
