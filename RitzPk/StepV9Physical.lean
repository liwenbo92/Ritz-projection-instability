import RitzPk.StepV9Record
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow.Aligned
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed PersistentReference FaithfulLift
open RitzPk.Completion.Public.PolynomialHistory PolynomialHistory.NodalImage
open Set Metric Filter
open PolynomialHistory.Centered
open scoped NNReal Topology Classical

variable {n k q s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {V : Aligned Ω} {K : ℝ≥0} {κ lo up : ℝ}

set_option maxHeartbeats 2300000 in
theorem centered_grid (V : Aligned Ω) (hd : 2 ≤ n+1) (hΩ : Ω ≤ B) (hK : 0 < (K:ℝ))
    (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) :
    ∃ (H : PersistentHistoryConstants (n+1) k) (A : Calibration H B) (κ lo up : ℝ),
      Scales V A K κ lo up ∧ 0 < κ ∧ 0 < lo ∧ 0 < up ∧
      ∀ {q s g : ℕ} {err : ℝ → ℝ} (W : Levels q err s g), W.r = W.m → H.minimumClockGap ≤ g → H.minimumClockGap ≤ s →
        ∃ X : SeedGrid.ReferenceRun V.R A W.m W.r, Sizes V W X κ lo up ∧ Recorded V.I k W.m W.r X.raw := by
  obtain ⟨J⟩ := seed.canonicalInputs hk hd
  have hi : V.I.support ⊆ (B : Set (E (n+1))) := V.I.support_inside.trans hΩ
  obtain ⟨D⟩ := SeedGrid.bank_exists V.I V.affine J
  obtain ⟨C⟩ := local_grids (by omega) V.I
  obtain ⟨U⟩ := prices_exist D C
  obtain ⟨κ,hκ,hshape⟩ := U.uniform_shapes
  let lo := U.rates.creation
  let up := U.upper
  let L := FixedChart.commonChartBound V.R
  have hL : 0 < L := FixedChart.commonChartBound_pos V.R
  have hlo : 0 < lo := U.rates.creation_pos
  have hup : 0 < up := U.upper_pos
  let p : SeedGrid.Parameters := {
    liftLower := 1/(K:ℝ)
    shape := 2*((K:ℝ)*L)^2*κ
    coarseLower := lo/(K:ℝ)
    coarseUpper := (K:ℝ)*up
    boundaryLower := lo/(K:ℝ)
    boundaryUpper := (K:ℝ)*up
    liftLower_pos := by positivity
    shape_pos := by positivity
    coarseLower_pos := by positivity
    coarseUpper_pos := by positivity
    boundaryLower_pos := by positivity
    boundaryUpper_pos := by positivity
    minimumClockGap := C.gap
    minimumClockGap_pos := C.gap_pos }
  let A := U.rates.bounds.calibration V.I hi p
  refine ⟨_,A,κ,lo,up,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,hκ,hlo,hup,?_⟩
  intro q s g err W he hg hs
  let X := U.run hi p W hs hg
  let Y := fun j => (U.stream hi p W hs hg j).toCursor
  refine ⟨X,⟨he,?_,fun j => hshape (Y j),fun j => ⟨(Y j).max_lower,(Y j).max_upper⟩,?_⟩,
    U.recorded hi p W hs hg⟩
  · intro j
    rw [← congrFun he j]
    exact ⟨_,U.follows hi p W hs hg j⟩
  · intro j i ht
    rw [← congrFun he j]
    exact ((Y j).boundary i ht).1

end RitzPk.Completion.Public.QualitativeFlow.Aligned
