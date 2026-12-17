import RitzPk.TrackV9Direct
import RitzPk.StepV9Located
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open GridLedger
variable {D : Bank I K} {G : LocalGrids I}

open QualitativeFlow RitzMain.Geometry.OrderedRefinement

open RitzPk.FitV9.Tube.Fold
open RitzPk.FitV8.Step (p)
open Filter
open scoped Topology

open FaithfulLift

structure Book (Z : Roots I) (k : ℕ) where
  H : PersistentHistoryConstants (n+1) k
  A : Calibration H Ω
  support : A.support = I.support
  chart : SeedGrid.Chart I
  κ : ℝ
  lo : ℝ
  up : ℝ
  shape_pos : 0 < κ
  lower_pos : 0 < lo
  upper_pos : 0 < up
  place : ∀ {q s g : ℕ} {err : ℝ → ℝ}, H.minimumClockGap ≤ s → H.minimumClockGap ≤ g →
    ∀ W : Levels q err s g, ∃ X : SeedGrid.ReferenceRun R A W.m W.r,
      Recorded I k W.m W.r X.raw ∧ Physical I k W.m W.r X.raw ∧ Exterior Z W.r X.raw ∧
      ∀ j, NodalImage.RefShape (X.raw j).mesh κ ∧
        (lo * dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
          (X.raw j).mesh.maxDiameter ≤ up * dyadic (W.m j)) ∧
        (∀ t, (((X.raw j).mesh.T t).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
          lo * dyadic (W.r j) ≤ diam ((X.raw j).mesh.T t).cell ∧
          diam ((X.raw j).mesh.T t).cell ≤ up * dyadic (W.r j)) ∧
        NodalImage.FineCurved (X.raw j).mesh (FixedChart.commonChartBound R * up) (dyadic (W.r j)) ∧
        physicalSectionScale (X.patch j).center (dyadic (W.m j) * A.η) ''
          closure (H.seed.geometry.outer : Set (E (n+1))) ⊆ hostAt chart (W.m j)

theorem bind (Z : Roots I) (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (hd : 2 ≤ n+1) (hk : 1 ≤ k) : Nonempty (Book Z k) := by
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨K⟩ := seed.canonicalInputs hk hd
  have hi := I.support_inside
  obtain ⟨G⟩ := local_grids (by omega) I
  obtain ⟨D⟩ := bank_exists I ha K
  obtain ⟨U⟩ := prices_exist D G
  obtain ⟨κ,hκ,hshape⟩ := U.uniform_shapes
  let L := FixedChart.commonChartBound R
  have hL : 0 < L := FixedChart.commonChartBound_pos R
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
  refine ⟨⟨U.rates.bounds.constants c,U.rates.bounds.calibration I hi c,rfl,
    D.chart,κ,lo,up,hκ,hlo,hup,?_⟩⟩
  intro q s g err hs hg W
  let X := U.run hi c W hs hg
  let Y := fun j => (U.stream hi c W hs hg j).toCursor
  have rec' := U.recorded hi c W hs hg
  exact ⟨X,rec',rec'.physical,rec'.exterior Z,fun j => ⟨hshape (Y j),
    ⟨(Y j).max_lower,(Y j).max_upper⟩,(Y j).boundary,(Y j).fine,U.run_inside hi c W hs hg j⟩⟩

end RitzPk.Completion.Public.PolynomialHistory.Centered
