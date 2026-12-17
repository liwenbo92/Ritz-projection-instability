import RitzPk.UnionV9Hosts
noncomputable section
set_option autoImplicit false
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

open FaithfulLift
variable {p q : ℕ} {P : BoundaryPresentation Ω p}

set_option maxHeartbeats 2400000 in
theorem rated_grid (T : ReconstructedBoundaryReference P)
    (I : Grid.InitialReservoir T.realization)
    (ha : T.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (hd : 2 ≤ n+1) (hΩ : Ω ≤ B) (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k)
    (err : ℝ → ℝ) (grids : Nonempty (LocalGrids I)) :
    ∃ U : LocatedGrid T I B k q err, U.H.seed.SourceRate U.H.degreePositive U.H.catalogue := by
  obtain ⟨K,hK⟩ := seed.canonicalInputs_with_rate_of_two_le hk hd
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
    place := ?_ },hK⟩
  intro s g hs hg W
  let X := U.run hi c W hs hg
  let Y := fun j => (U.stream hi c W hs hg j).toCursor
  refine ⟨X,⟨rfl,rfl,fun j => hshape (Y j),?_,?_⟩,U.recorded hi c W hs hg,fun j => ⟨_,U.follows hi c W hs hg j⟩,fun j => (Y j).fine,U.run_inside hi c W hs hg⟩
  · intro j
    change 2*(lo/2)*dyadic (W.m j) ≤ _ ∧ _ ≤ 2*up*dyadic (W.m j)
    rw [show 2*(lo/2) = lo by ring,mul_assoc 2 up]
    exact ⟨(Y j).max_lower,mul_le_mul_of_nonneg_left (Y j).max_upper (by norm_num)⟩
  · intro j t ht
    change 2*(lo/2)*dyadic (W.r j) ≤ _ ∧ _ ≤ 2*up*dyadic (W.r j)
    rw [show 2*(lo/2) = lo by ring,mul_assoc 2 up]
    exact ⟨((Y j).boundary t ht).1,mul_le_mul_of_nonneg_left ((Y j).boundary t ht).2 (by norm_num)⟩

end RitzPk.Completion.Public.PolynomialHistory.Centered

noncomputable section
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.SuppliedNormalized
open RitzPk.Completion.Geometry.PersistentCommonInput
open PersistentReference PersistentFixed SeedGrid Set MeasureTheory Filter
open scoped Classical ENNReal Distributions Topology

variable {n q k s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}
  {R : FixedRealization Ω} {seams : Set (E (n+1))} {G : PolynomialGeometryConstants}

namespace Packets
theorem centeredSeparated (Y : GeometricRun Ω A W)
    {I : Grid.InitialReservoir R} (T : SeedGrid.Chart I) (hΩ : Ω ≤ B)
    (high : ∀ j, n+1+5 ≤ W.m j) (hi : Function.Injective W.m)
    (sub : ∀ j, body Y j ⊆ Centered.hostAt T (W.m j)) :
    Nonempty (SeparatedHosts B A.support (body Y)) := by
  refine ⟨⟨fun _ => seedBody_compact _ _ _,fun j => (Y.patch j).body,
    fun i j hij => (Centered.hostAt_disjoint T T (high i) (high j) (hi.ne hij)).mono (sub i) (sub j),
    Centered.centerLimit T,hΩ (Centered.limit_inside T),fun j h => Centered.limit_misses T T (high j) (sub j h),?_⟩⟩
  intro x hx
  obtain ⟨U,hU,hxU,hf⟩ := Centered.hostAt_finite T (fun _ => T) W.m high hi x hx
  refine ⟨U,hU,hxU,hf.subset ?_⟩
  rintro j ⟨y,hy,h⟩
  exact ⟨y,hy,sub j h⟩

end Packets
end RitzPk.Completion.Public.PolynomialHistory
