import RitzPk.Completion.Public.PolynomialTransportLimit
import RitzPk.Completion.Public.PolynomialSingleSupply
import RitzPk.Completion.Geometry.PersistentFixedApproximation

/-! Geometric sufficient conditions for the actual comparison. Density
and strong transport are consequences. The displacement and normal
estimates remain explicitly tied to the final physical meshes. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set Metric MeasureTheory Filter
open RitzPk.Completion.Geometry.FaithfulLift RitzPk.Completion.Geometry.PersistentFixed
open scoped Classical NNReal ENNReal Topology

variable {d k q start gap : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {err : ℝ → ℝ} {H : PersistentHistoryConstants d k} {C : StructuralConstants d B}
  {W : Levels q err start gap} {β : ℝ}

structure ChartComparison (T : History Ω C H W β) (R : FixedRealization Ω)
    (seams : Set (E d)) (G : PolynomialGeometryConstants) where
  ambientContains : Ω ≤ B
  bounded : Bornology.IsBounded (B : Set (E d))
  raw : ℕ → RawSubdivision R
  actual : ∀ j, (raw j).mesh = T.reference j
  κ : ℝ
  κ_pos : 0 < κ
  referenceShape : ∀ j i, 0 < physicalInradius ((raw j).mesh.T i).refCell ∧
    diam ((raw j).mesh.T i).refCell / physicalInradius ((raw j).mesh.T i).refCell ≤ κ
  K : ℝ≥0
  cost : graphCost d K ≤ G.transport
  chart : ∀ j, ChartLift (T.reference j) (T.mesh j) (T.physicalCell j) K
  compatible : ∀ J, (T.mesh J).FaceToFace ∧ (T.mesh J).CompatibleMaps ∧ (T.mesh J).BoundaryFitted
  polynomial : ∀ J, (T.mesh J).PolynomialGeometryOn q
  regularCell : ∀ J i, RegularCellExtension ((T.mesh J).T i) q
  regularInverse : ∀ J i, ∃ U : Set (E d), IsOpen U ∧ ((T.mesh J).T i).cell ⊆ U ∧
    ContDiffOn ℝ (q+1) ((T.mesh J).T i).inverse U
  supportOriginal : C.support ⊆ (Ω : Set (E d))
  supportFixed : ∀ J, ∀ x ∈ C.support, (chart J).home x = x
  seamsClosed : IsClosed seams
  seamsFixed : ∀ J, ∀ x ∈ seams, (chart J).home x = x
  boundaryNodes : ∀ J i s,
    (T.mesh J).physicalFace i s ⊆ frontier (T.domain J : Set (E d)) →
    ∀ a : Fin (d+1) → ℕ, (∑ t, a t) = q → (∀ t, t ∉ s → a t = 0) →
      ((T.mesh J).T i).forward ((q : ℝ)⁻¹ • ∑ t, (a t : ℝ) • (T.mesh J).vertices i t) ∈
        frontier (Ω : Set (E d))
  commonCharts : ∀ J, HasUniformLipschitzBoundary (T.domain J : Set (E d)) G.chartRadius G.chartSlope
  normalized : ∀ J, (T.mesh J).MetricBounds G.normalized
  displacement : ∀ J x, dist ((chart J).home x) x ≤
    G.comparison * (T.mesh J).maxDiameter^(q+1)
  lipschitz : ∀ J x y,
    dist ((chart J).home x-x) ((chart J).home y-y) ≤
      G.comparison * (T.mesh J).maxDiameter^q * dist x y
  normals : ∀ J, ∃ exceptional : Set (E d),
    (MeasureTheory.Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) exceptional = 0 ∧
    ∀ x ∈ frontier (Ω : Set (E d)) \ seams,
      let y := (chart J).home x
      y ∉ exceptional → ∃ n nJ : E d,
        IsOutwardNormal Ω x n ∧ IsOutwardNormal (T.domain J) y nJ ∧
        dist nJ n ≤ G.comparison*(T.mesh J).maxDiameter^q ∧
        ∀ p ∈ frontier (Ω : Set (E d)), dist y p = infDist y (frontier (Ω : Set (E d))) →
          ∃ np : E d, IsOutwardNormal Ω p np ∧
            dist nJ np ≤ G.comparison*(T.mesh J).maxDiameter^q
  forwardDerivatives : ∀ j, 1 ≤ j → j ≤ q →
    ∀ J i x, x ∈ ((T.mesh J).T i).refCell →
      ‖iteratedFDeriv ℝ j ((T.mesh J).T i).forward x‖ ≤
        G.forward j * Metric.diam ((T.mesh J).T i).cell ^ j
  inverseDerivatives : ∀ j, 1 ≤ j → j ≤ q+1 →
    ∀ J i x, x ∈ ((T.mesh J).T i).cell →
      ‖iteratedFDeriv ℝ j ((T.mesh J).T i).inverse x‖ ≤
        G.inverse j * (Metric.diam ((T.mesh J).T i).cell)^(-(j : ℝ))

namespace History
variable (T : History Ω C H W β)

theorem fine_of_gap (hg : 1 ≤ gap) :
    Tendsto (fun j => (T.mesh j).maxDiameter) atTop (𝓝 0) := by
  have ht := (dyadic_tendsto_zero.comp (W.cofinal hg)).const_mul H.coarseUpper
  refine squeeze_zero (fun j => (T.minimum_pos j).le.trans
    (T.mesh j).minDiameter_le_maxDiameter) (fun j => (T.actualMaximum j).2) ?_
  simpa only [Function.comp_apply, mul_zero] using ht

theorem reference_fine (hg : 1 ≤ gap) :
    Tendsto (fun j => (T.reference j).maxDiameter) atTop (𝓝 0) := by
  have hu (j : ℕ) :
      (T.reference j).maxDiameter ≤ (T.mesh j).maxDiameter / H.liftLower := by
    apply csSup_le (T.reference j).diameterValues_nonempty
    rintro _ ⟨t, rfl⟩
    apply (le_div_iff₀ H.liftLower_pos).mpr
    rw [mul_comm]
    exact (T.physicalCellLower j t).trans
      (le_csSup (T.mesh j).diameterValues_finite.bddAbove (mem_range_self _))
  have hlo (j : ℕ) : 0 ≤ (T.reference j).maxDiameter := by
    let t : Fin (T.reference j).n := ⟨0, (T.reference j).nPos⟩
    have hd : 0 ≤ Metric.diam ((T.reference j).T t).cell := Metric.diam_nonneg
    exact hd.trans
      (le_csSup (T.reference j).diameterValues_finite.bddAbove (mem_range_self t))
  exact squeeze_zero hlo hu (by simpa only [zero_div] using
    (T.fine_of_gap hg).div_const H.liftLower)

end History

namespace ChartComparison
variable {R : FixedRealization Ω} {seams : Set (E d)} {G : PolynomialGeometryConstants}
  {T : History Ω C H W β} (Q : ChartComparison T R seams G)

include Q in
theorem dense (hd : 2 ≤ d) (hg : 1 ≤ gap) (u : H01 Ω) (ε : ℝ) (he : 0 < ε) :
    ∃ i, ∃ v : ((T.reference i).pkStage k).V, ‖u - (show H01 Ω from v.val)‖ < ε := by
  have hf : Tendsto (fun j => (Q.raw j).mesh.maxDiameter) atTop (𝓝 0) := by
    simp only [Q.actual]
    exact T.reference_fine hg
  obtain ⟨i, hi⟩ := (Geometry.PersistentFixed.allLater_H01Approximation (by omega)
    R Q.raw Q.κ_pos Q.referenceShape hf k H.degreePositive u ε he).exists
  refine ⟨i, ?_⟩
  rw [← Q.actual i]
  exact hi

theorem strong (hd : 2 ≤ d) (hq : 1 ≤ q) (hg : 1 ≤ gap) (u : H01 Ω) :
    Tendsto (fun j => ‖H01_inclusion (T.inner j) (((Q.chart j).transport k).map u) -
      H01_inclusion Q.ambientContains u‖) atTop (𝓝 0) := by
  let p (l j : ℕ) : ℝ≥0 := ⟨G.comparison * (T.mesh j).maxDiameter^l,
    mul_nonneg G.comparison_pos.le (pow_nonneg ((T.minimum_pos j).le.trans
      (T.mesh j).minDiameter_le_maxDiameter) _)⟩
  have hp (l : ℕ) (hl : l ≠ 0) : Tendsto (fun j => (p l j : ℝ)) atTop (𝓝 0) := by
    simpa only [p, zero_pow hl, mul_zero] using!
      ((T.fine_of_gap hg).pow l).const_mul G.comparison
  exact strong_chart_limit Q.chart k hd Q.ambientContains T.inner Q.bounded (p (q+1)) (p q)
    (hp _ (by omega)) (hp _ (by omega)) Q.displacement Q.lipschitz u

def comparison (hd : 2 ≤ d) (hq : 1 ≤ q) (hg : 1 ≤ gap) : Comparison T R seams G where
  ambientContains := Q.ambientContains
  unchanged j := by rw [← Q.actual j]; exact (Q.raw j).fixedRefinement
  dense := Q.dense hd hg
  lift j := (Q.chart j).full k
  physicalCellImage j := (Q.chart j).image_cell
  compatible := Q.compatible
  polynomial := Q.polynomial
  regularCell := Q.regularCell
  regularInverse := Q.regularInverse
  forwardNormBound j u := ((Q.chart j).norm_bound k u).trans
    (mul_le_mul_of_nonneg_right Q.cost (norm_nonneg _))
  inverseNormBound j u := ((Q.chart j).reverse.norm_bound k u).trans
    (mul_le_mul_of_nonneg_right Q.cost (norm_nonneg _))
  strongTransport := Q.strong hd hq hg
  supportOriginal := Q.supportOriginal
  supportFixed := Q.supportFixed
  globalHomeomorphism j := (Q.chart j).home
  globalMap _ := rfl
  domainImage j := (Q.chart j).image
  seamsClosed := Q.seamsClosed
  seamsFixed := Q.seamsFixed
  boundaryNodes := Q.boundaryNodes
  commonCharts := Q.commonCharts
  normalized := Q.normalized
  displacement := Q.displacement
  lipschitz := Q.lipschitz
  normals := Q.normals
  forwardDerivatives := Q.forwardDerivatives
  inverseDerivatives := Q.inverseDerivatives

end ChartComparison
end RitzPk.Completion.Public.PolynomialHistory
