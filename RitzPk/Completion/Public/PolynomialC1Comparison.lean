import RitzPk.Completion.Public.PolynomialStagewise
import RitzPk.Completion.Public.PolynomialChartComparison
import RitzPk.Completion.Public.PolynomialLimitComparison

/-! The homeomorphism residual tends to zero on an arbitrary modulus.
The amplitude and all positive forward derivatives have linear bounds;
the inverse estimates still use the actual cell diameters. -/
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

structure C1Comparison (T : History Ω C H W β) (R : FixedRealization Ω)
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
  b : ℕ → ℝ≥0
  small : Tendsto (fun j => (b j : ℝ)) atTop (𝓝 0)
  displacement : ∀ J x, dist ((chart J).home x) x ≤ G.comparison * (T.mesh J).maxDiameter
  lipschitz : ∀ J x y, dist ((chart J).home x-x) ((chart J).home y-y) ≤ (b J : ℝ)*dist x y
  normals : ∀ J, ∃ exceptional : Set (E d),
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) exceptional = 0 ∧
    ∀ x ∈ frontier (Ω : Set (E d)), (chart J).home x ∉ exceptional →
      ∃ n nJ : E d, IsOutwardNormal Ω x n ∧
        IsOutwardNormal (T.domain J) ((chart J).home x) nJ ∧ dist nJ n ≤ 2*(b J : ℝ)
  forwardDerivatives : ∀ j, 1 ≤ j → j ≤ q →
    ∀ J i x, x ∈ ((T.mesh J).T i).refCell →
      ‖iteratedFDeriv ℝ j ((T.mesh J).T i).forward x‖ ≤
        G.forward j * Metric.diam ((T.mesh J).T i).cell
  inverseDerivatives : ∀ j, 1 ≤ j → j ≤ q+1 →
    ∀ J i x, x ∈ ((T.mesh J).T i).cell →
      ‖iteratedFDeriv ℝ j ((T.mesh J).T i).inverse x‖ ≤
        G.inverse j * (Metric.diam ((T.mesh J).T i).cell)^(-(j : ℝ))

namespace C1Comparison
variable {R : FixedRealization Ω} {seams : Set (E d)} {G : PolynomialGeometryConstants}
  {T : History Ω C H W β} (Q : C1Comparison T R seams G)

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

theorem strong (hd : 2 ≤ d) (hg : 1 ≤ gap) (u : H01 Ω) :
    Tendsto (fun j => ‖H01_inclusion (T.inner j) (((Q.chart j).transport k).map u) -
      H01_inclusion Q.ambientContains u‖) atTop (𝓝 0) := by
  let a (j : ℕ) : ℝ≥0 := ⟨G.comparison * (T.mesh j).maxDiameter,
    mul_nonneg G.comparison_pos.le ((T.minimum_pos j).le.trans
      (T.mesh j).minDiameter_le_maxDiameter)⟩
  have ha : Tendsto (fun j => (a j : ℝ)) atTop (𝓝 0) := by
    simpa only [a, mul_zero] using! (T.fine_of_gap hg).const_mul G.comparison
  exact strong_chart_limit Q.chart k hd Q.ambientContains T.inner Q.bounded a Q.b
    ha Q.small Q.displacement Q.lipschitz u

def comparison (hd : 2 ≤ d) (hg : 1 ≤ gap) : LimitComparison T R seams G where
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
  strongTransport := Q.strong hd hg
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
  b := Q.b
  lipschitz := Q.lipschitz

variable {ell Λ ν : ℝ}

include Q in
theorem finish (S : Ready H β start gap) (hd : 2 ≤ d) (hg : 1 ≤ gap)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (paid : W.Paid (charge H Λ ν) ν H.rho) :
    ∃ X : MovingPolynomialExtras Ω B q k hd C ell Λ ν (T.family S hd hell hΛ hν paid),
      X.original = R ∧ X.originalSeams = seams ∧
      Nonempty (QualitativePolynomialRates X G) ∧ QualitativeNormalConvergence X := by
  let X := (Q.comparison hd hg).extras S hd hell hΛ hν paid
  let E₀ : PolynomialStagewise.Estimates X G :=
    ⟨rfl,rfl,rfl,rfl,Q.displacement,Q.forwardDerivatives,Q.inverseDerivatives⟩
  refine ⟨X,rfl,rfl,⟨E₀.finish⟩,?_⟩
  intro ε he
  have ht : Tendsto (fun j => 2*(Q.b j : ℝ)) atTop (𝓝 0) := by
    simpa using Q.small.const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds he)] with j hj
  obtain ⟨U,hU,h⟩ := Q.normals j
  refine ⟨U,hU,?_⟩
  intro x hx hy
  obtain ⟨n,v,hn,hv,hb⟩ := h x hx hy
  exact ⟨n,v,hn,hv,hb.trans_lt hj⟩

end C1Comparison
end RitzPk.Completion.Public.PolynomialHistory
