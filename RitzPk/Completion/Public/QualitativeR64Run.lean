import RitzPk.Completion.Public.QualitativeR64Alignment
import RitzPk.Completion.Public.PolynomialSingleConstruction

/-!
# One calibrated grid for an arbitrary fixed distortion

The distortion is paid once in each direction. The ledger, fresh cells,
retained affine patches and positions come from exactly the raw run used
by the ordered descent argument. No new grid is selected for a bound.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow.Aligned
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed PersistentReference FaithfulLift
open RitzPk.Completion.Public.PolynomialHistory PolynomialHistory.NodalImage
open Set Metric Filter
open scoped NNReal Topology Classical

variable {n k q s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {V : Aligned Ω} {K : ℝ≥0} {κ lo up : ℝ}

structure Scales (V : Aligned Ω) (A : Calibration H B)
    (K : ℝ≥0) (κ lo up : ℝ) : Prop where
  support : A.support = V.I.support
  lift : H.liftLower = 1/(K:ℝ)
  shape : A.shape = 2*((K:ℝ)*FixedChart.commonChartBound V.R)^2*κ
  coarseLower : H.coarseLower = lo/(K:ℝ)
  coarseUpper : H.coarseUpper = (K:ℝ)*up
  boundaryLower : H.boundaryLower = lo/(K:ℝ)
  boundaryUpper : H.boundaryUpper = (K:ℝ)*up

structure Sizes (V : Aligned Ω) (W : Levels q err s g)
    (X : SeedGrid.ReferenceRun V.R A W.m W.r) (κ lo up : ℝ) : Prop where
  equal : W.r = W.m
  follows : ∀ j, Follows V.I (W.m j) (X.raw j)
  shape : ∀ j, RefShape (X.raw j).mesh κ
  maximum : ∀ j, lo*dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
    (X.raw j).mesh.maxDiameter ≤ up*dyadic (W.m j)
  boundary : ∀ j i, (((X.raw j).mesh.T i).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
    lo * dyadic (W.m j) ≤ diam ((X.raw j).mesh.T i).cell

set_option maxHeartbeats 2300000 in
theorem grid (V : Aligned Ω) (hd : 2 ≤ n+1) (hΩ : Ω ≤ B) (hK : 0 < (K:ℝ))
    (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) :
    ∃ (H : PersistentHistoryConstants (n+1) k) (A : Calibration H B) (κ lo up : ℝ),
      Scales V A K κ lo up ∧ 0 < κ ∧ 0 < lo ∧ 0 < up ∧
      ∀ {q s g : ℕ} {err : ℝ → ℝ} (W : Levels q err s g), W.r = W.m → 1 ≤ g → 1 ≤ s →
        ∃ X : SeedGrid.ReferenceRun V.R A W.m W.r, Sizes V W X κ lo up := by
  obtain ⟨J⟩ := seed.canonicalInputs hk hd
  have hi : V.I.support ⊆ (B : Set (E (n+1))) := V.I.support_inside.trans hΩ
  obtain ⟨D⟩ := SeedGrid.bank_exists V.I V.affine J
  obtain ⟨U⟩ := SeedGrid.budget_exists D
  obtain ⟨κ,hκ,hshape⟩ := SeedGrid.uniform_shapes U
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
    minimumClockGap := 1
    minimumClockGap_pos := zero_lt_one }
  let A := U.rates.bounds.calibration V.I hi p
  refine ⟨_,A,κ,lo,up,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,hκ,hlo,hup,?_⟩
  intro q s g err W he hg hs
  have hm : StrictMono W.m := strictMono_nat_of_lt_succ (fun i => by
    have h := W.step i
    omega)
  have hfirst : 1 ≤ W.m 0 := hs.trans W.ready
  have aux : ∃ X : SeedGrid.ReferenceRun V.R A W.m W.r, ∀ j,
      Follows V.I (W.m j) (X.raw j) ∧ RefShape (X.raw j).mesh κ ∧
      (lo*dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
        (X.raw j).mesh.maxDiameter ≤ up*dyadic (W.m j)) ∧
      ∀ i, (((X.raw j).mesh.T i).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
        lo * dyadic (W.m j) ≤ diam ((X.raw j).mesh.T i).cell := by
    rw [he]
    refine ⟨U.run hi p W.m hm hfirst,?_⟩
    intro j
    let Y := (U.stream hi p W.m hm hfirst j).toState
    exact ⟨follows_run U hi p W.m hm hfirst j,hshape Y,
      ⟨U.max_lower hi p W.m hm hfirst j,U.max_upper Y⟩,U.frontier_floor hi p W.m hm hfirst j⟩
  obtain ⟨X,hX⟩ := aux
  exact ⟨X,he,fun j => (hX j).1,fun j => (hX j).2.1,
    fun j => (hX j).2.2.1,fun j => (hX j).2.2.2⟩

private theorem shrink {a b x y h : ℝ} (hK : 0 < (K:ℝ))
    (h₁ : a*h ≤ x) (h₂ : x ≤ b*h) (h₃ : x ≤ (K:ℝ)*y) (h₄ : y ≤ (K:ℝ)*x) :
    a/(K:ℝ)*h ≤ y ∧ y ≤ (K:ℝ)*b*h := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hK,mul_comm y (K:ℝ),mul_assoc (K:ℝ) b]
  exact ⟨h₁.trans h₃,h₄.trans (mul_le_mul_of_nonneg_left h₂ hK.le)⟩

set_option maxHeartbeats 1800000 in
def liftRun [NeZero K] (hd : 2 ≤ n+1) (hK : 0 < (K:ℝ)) (hκ : 0 < κ)
    (L : Scales V A K κ lo up) (X : SeedGrid.ReferenceRun V.R A W.m W.r)
    (sz : Sizes V W X κ lo up) (Y : ∀ j, Stage (X.raw j).realization q K)
    (hin : ∀ j, (Y j).domain ≤ B) : GeometricRun Ω A W where
  domain j := (Y j).domain
  mesh j := (Y j).mesh
  inner := hin
  supportInside j x hx := by
    have hs := L.support.subset hx
    exact ⟨x,V.I.support_inside hs,V.support_fixed (S := X.raw j) (Y j) x hs⟩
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

end RitzPk.Completion.Public.QualitativeFlow.Aligned
