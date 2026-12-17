import RitzPk.SiteV9Core
import RitzPk.OrbitV9Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09.CenterRun
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion RitzPk.Completion.Public RitzPk.Completion.Geometry
open PersistentReference PersistentFixed PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.Centered RegularPhysical Inputs Set Metric Filter MeasureTheory
open scoped Classical Distributions Topology NNReal ENNReal
variable {n k m : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : ClosedFaces Ω m} {I : Grid.InitialReservoir P.realization}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

open SeedGrid
structure Sites (P : ClosedFaces Ω m)
    (I : Grid.InitialReservoir P.realization) (k : ℕ) where
  H : PersistentHistoryConstants (n+1) k
  A : Calibration H Ω
  support : A.support = I.support
  chart : Chart I
  κ : ℝ
  up : ℝ
  shape_pos : 0 < κ
  upper_pos : 0 < up
  first : ℕ
  place : ∀ {s g : ℕ}, first ≤ s → H.minimumClockGap ≤ g → ∀ W : Levels 1 (fun t => t^1) s g,
    ∃ X : SeedGrid.ReferenceRun P.realization A W.m W.r,
      Active.Sizes (P := P) (W := W) X κ ∧ Recorded I k W.m W.r X.raw ∧
        ∀ j, physicalSectionScale (X.patch j).center (dyadic (W.m j) * A.η) ''
          closure (H.seed.geometry.outer : Set (E (n+1))) ⊆ hostAt chart (W.m j)

/- The scalar comparison enters once, when choosing each physical stage.
The raw run, ledger, patch, and separation are never chosen again. -/
set_option maxHeartbeats 2400000 in
theorem sites (P : ClosedFaces Ω m)
    (I : Grid.InitialReservoir P.realization)
    (ha : P.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (hd : 2 ≤ n+1) (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k)
 :
    Nonempty (Sites P I k) := by
  obtain ⟨K⟩ := seed.canonicalInputs hk hd
  have hi : I.support ⊆ (Ω : Set (E (n+1))) := I.support_inside
  obtain ⟨G⟩ := local_grids (by omega) I
  obtain ⟨D⟩ := bank_exists I ha K
  obtain ⟨U⟩ := prices_exist D G
  obtain ⟨κ,hκ,hshape⟩ := U.uniform_shapes
  let L := FixedChart.commonChartBound P.realization
  have hL : 0 < L := FixedChart.commonChartBound_pos P.realization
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
  refine ⟨X,⟨rfl,rfl,fun j => hshape (Y j),?_,?_⟩,U.recorded hi c W hs hg,U.run_inside hi c W hs hg⟩
  · intro j
    change 2*(lo/2)*dyadic (W.m j) ≤ _ ∧ _ ≤ 2*up*dyadic (W.m j)
    rw [show 2*(lo/2) = lo by ring,mul_assoc 2 up]
    exact ⟨(Y j).max_lower,mul_le_mul_of_nonneg_left (Y j).max_upper (by norm_num)⟩
  · intro j t ht
    change 2*(lo/2)*dyadic (W.r j) ≤ _ ∧ _ ≤ 2*up*dyadic (W.r j)
    rw [show 2*(lo/2) = lo by ring,mul_assoc 2 up]
    exact ⟨((Y j).boundary t ht).1,mul_le_mul_of_nonneg_left ((Y j).boundary t ht).2 (by norm_num)⟩

end RitzPk.PreparedV09.CenterRun
