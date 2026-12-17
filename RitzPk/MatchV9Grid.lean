import RitzPk.MatchV9Target
import RitzPk.BraidV9Lip
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace RitzPk.FitV9.Tube.Fold.Match
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed FaithfulLift
open PolynomialHistory PolynomialHistory.NodalImage
open scoped Classical Topology NNReal ContDiff Distributions
variable {n k q s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {K : ℝ≥0} {κ lo up : ℝ} {G : PolynomialGeometryConstants}
  {ell Λ ν : ℝ}

open PersistentFrozen Inputs
variable {v : ℕ} {V : Target Ω v}
structure Scales (V : Target Ω v) (A : Calibration H B)
    (K : ℝ≥0) (κ lo up : ℝ) : Prop where
  support : A.support = V.I.support
  lift : H.liftLower = 1/(K:ℝ)
  shape : A.shape = 2*((K:ℝ)*FixedChart.commonChartBound V.R)^2*κ
  coarseLower : H.coarseLower = lo/(K:ℝ)
  coarseUpper : H.coarseUpper = (K:ℝ)*up
  boundaryLower : H.boundaryLower = lo/(K:ℝ)
  boundaryUpper : H.boundaryUpper = (K:ℝ)*up

structure Sizes (V : Target Ω v) (W : Levels q err s g)
    (X : SeedGrid.ReferenceRun V.R A W.m W.r) (κ lo up : ℝ) : Prop where
  equal : W.r = W.m
  shape : ∀ j, RefShape (X.raw j).mesh κ
  maximum : ∀ j, lo*dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
    (X.raw j).mesh.maxDiameter ≤ up*dyadic (W.m j)
  boundary : ∀ j i, (((X.raw j).mesh.T i).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
    lo * dyadic (W.m j) ≤ diam ((X.raw j).mesh.T i).cell

open Centered
set_option maxHeartbeats 2300000 in
theorem shared_grid (V : Target Ω v) (hd : 2 ≤ n+1) (hΩ : Ω ≤ B) (hK : 0 < (K:ℝ))
    (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) :
    ∃ (H : PersistentHistoryConstants (n+1) k) (A : Calibration H B) (κ lo up : ℝ),
      Scales V A K κ lo up ∧ 0 < κ ∧ 0 < lo ∧ 0 < up ∧
      ∀ {q s g : ℕ} {err : ℝ → ℝ} (W : Levels q err s g), W.r = W.m → H.minimumClockGap ≤ g → H.minimumClockGap ≤ s →
        ∃ X : SeedGrid.ReferenceRun V.R A W.m W.r, Sizes V W X κ lo up ∧ Recorded V.I k W.m W.r X.raw ∧
          ∃ T : SeedGrid.Chart V.I, ∀ j, seedBody A (W.m j) (X.patch j).center ⊆ Centered.hostAt T (W.m j) := by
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
  refine ⟨X,⟨he,fun j => hshape (Y j),fun j => ⟨(Y j).max_lower,(Y j).max_upper⟩,?_⟩,
    U.recorded hi p W hs hg,D.chart,U.run_inside hi p W hs hg⟩
  · intro j i ht
    rw [← congrFun he j]
    exact ((Y j).boundary i ht).1

private theorem shrink {a b x y h : ℝ} (hK : 0 < (K:ℝ))
    (h₁ : a*h ≤ x) (h₂ : x ≤ b*h) (h₃ : x ≤ (K:ℝ)*y) (h₄ : y ≤ (K:ℝ)*x) :
    a/(K:ℝ)*h ≤ y ∧ y ≤ (K:ℝ)*b*h := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hK,mul_comm y (K:ℝ),mul_assoc (K:ℝ) b]
  exact ⟨h₁.trans h₃,h₄.trans (mul_le_mul_of_nonneg_left h₂ hK.le)⟩

set_option maxHeartbeats 1800000 in
def liftRun [NeZero K] (hd : 2 ≤ n+1) (hK : 0 < (K:ℝ)) (hκ : 0 < κ)
    (L : Scales V A K κ lo up) (X : SeedGrid.ReferenceRun V.R A W.m W.r)
    (sz : Sizes V W X κ lo up) (Y : ∀ j, Stage (X.raw j).realization q K)
    (fixed : ∀ j, EqOn (Y j).home id V.core) (hin : ∀ j, (Y j).domain ≤ B) : GeometricRun Ω A W where
  domain j := (Y j).domain
  mesh j := (Y j).mesh
  inner := hin
  supportInside j x hx := by
    have hs := L.support.subset hx
    exact ⟨x,V.I.support_inside hs,fixed j (V.support hs)⟩
  shape j := by
    rw [L.shape]
    exact (Y j).toMotion.shape (by omega) hκ (sz.shape j)
      (FixedChart.commonChartBound_pos V.R)
      (fun i => FixedChart.chartBound_le_common V.R ((X.raw j).parent i))
  faces j := (Y j).conforms.1
  reference j := (X.raw j).mesh
  transitions := X.transitions
  ledger := X.ledger
  physicalCell _ := Equiv.refl _
  physicalCellLower j i := by
    rw [L.lift,div_mul_eq_mul_div,one_mul,div_le_iff₀ hK,mul_comm _ (K:ℝ)]
    exact ((Y j).toMotion.diam_bounds i).1
  boundaryWitness j := (Y j).boundary_witness (by omega)
  boundary j i hi := by
    rw [L.boundaryLower,L.boundaryUpper,congrFun sz.equal j]
    have hb := (Y j).toMotion.diam_bounds i
    exact shrink hK (sz.boundary j i (((Y j).toMotion.boundary_iff i).mp hi))
      ((CompatibleNodal.cell_diameter_le_maximum (X.raw j).mesh i).trans (sz.maximum j).2)
      hb.1 hb.2
  maximum j := by
    rw [L.coarseLower,L.coarseUpper]
    exact shrink hK (sz.maximum j).1 (sz.maximum j).2 (Y j).maximum.1 (Y j).maximum.2
  patch j := retain (R := (X.raw j).realization) (X.patch j) (Y j)
  inserted := X.inserted
  wrapper := X.wrapper

end RitzPk.FitV9.Tube.Fold.Match
end
