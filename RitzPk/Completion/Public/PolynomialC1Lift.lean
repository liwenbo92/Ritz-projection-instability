import RitzPk.Completion.Public.PolynomialC1Secants
import RitzPk.Completion.Public.PolynomialC1Extension
import RitzPk.Completion.Public.PolynomialSingleEstimates
import RitzPk.Completion.Public.PolynomialC1Comparison

/-! The same C¹ realization supplies every positive interpolation degree.
Choose one vanishing Lipschitz budget before any grading request. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω B : TopologicalSpace.Opens (E d)} {U : FixedRealization Ω}

structure C1Controlled (G : PolynomialGeometryConstants)
    (B : TopologicalSpace.Opens (E d)) (b : ℝ≥0) {K : ℝ≥0} (Y : Stage U q K) : Prop where
  inside : Y.domain ≤ B
  charts : HasUniformLipschitzBoundary (Y.domain : Set (E d)) G.chartRadius G.chartSlope
  normalized : Y.mesh.MetricBounds G.normalized
  value : ∀ x, dist (Y.home x) x ≤ G.comparison * Y.mesh.maxDiameter
  secant : ∀ x y, dist (Y.home x-x) (Y.home y-y) ≤ (b:ℝ) * dist x y
  forward : ∀ j, 1 ≤ j → ∀ i x, x ∈ (Y.mesh.T i).refCell →
    ‖iteratedFDeriv ℝ j (Y.mesh.T i).forward x‖ ≤ G.forward j * diam (Y.mesh.T i).cell
  inverse : ∀ j, 1 ≤ j → j ≤ q+1 → ∀ i x, x ∈ (Y.mesh.T i).cell →
    ‖iteratedFDeriv ℝ j (Y.mesh.T i).inverse x‖ ≤ G.inverse j * diam (Y.mesh.T i).cell ^ (-(j : ℝ))

set_option maxHeartbeats 1400000 in
theorem uniform_c1_lift (hd : 2 ≤ d) (hq : 1 ≤ q)
    (R : FixedRealization Ω) (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    (hc : ∀ i, ∀ x ∈ (R.mesh.T i).refCell, ContDiffAt ℝ 1 (R.mesh.T i).forward x)
    (hB : Buffer Ω B) {κ lo up : ℝ} (hκ : 0 < κ) (hlo : 0 < lo) (hup : 0 < up) :
    ∃ (G : PolynomialGeometryConstants) (first : ℕ) (b : ℕ → ℝ≥0),
      graphCost d 2 ≤ G.transport ∧ Tendsto (fun j => (b j:ℝ)) atTop (𝓝 0) ∧
      ∀ m : ℕ, first ≤ m → ∀ S : RawSubdivision R, RefShape S.mesh κ →
        lo * dyadic m ≤ S.mesh.maxDiameter → S.mesh.maxDiameter ≤ up * dyadic m →
        ∃ Y : Stage S.realization q, C1Controlled G B (b m) Y := by
  have hd' : 0 < d := by omega
  obtain ⟨L,hL,hnorm⟩ := subdivision_metric hd' R hκ
  obtain ⟨F,hF,hfor⟩ := stage_forward_linear hd' hq
  obtain ⟨I,hI,hinv⟩ := stage_inverse_rates hd' hq hL
  obtain ⟨C,δ,r,l,ω,hC,hδ,hr,hω,hext⟩ :=
    c1_extend hd' hq hLip R hκ hup (c1_secants hd' hq R hc hκ hup)
  let a := lo/2
  have ha : 0 < a := half_pos hlo
  let G : PolynomialGeometryConstants := {
    comparison := C/a
    comparison_pos := div_pos hC ha
    chartRadius := r
    chartRadius_pos := hr
    chartSlope := l
    normalized := L
    normalized_pos := hL
    forward := F
    forward_pos := hF
    inverse := I
    inverse_pos := hI
    transport := max 1 (graphCost d 2)
    transport_pos := zero_lt_one.trans_le (le_max_left _ _) }
  have ht : Tendsto dyadic atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨dyadic_tendsto_zero,Eventually.of_forall dyadic_pos⟩
  have hv : Tendsto (fun m => C*dyadic m) atTop (𝓝 0) := by
    simpa using dyadic_tendsto_zero.const_mul C
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 ((dyadic_tendsto_zero.eventually
    (gt_mem_nhds hδ)).and (hv.eventually (gt_mem_nhds zero_lt_one)))
  refine ⟨G,m₀,fun m => ω (dyadic m),le_max_right _ _,?_,?_⟩
  · have hcoe : Continuous (fun z : ℝ≥0 => (z : ℝ)) := continuous_subtype_val
    exact (hcoe.tendsto 0).comp (hω.comp ht)
  intro m hm S hs hlo' hup'
  obtain ⟨hsmall,hunit⟩ := hm₀ m hm
  obtain ⟨X,hval,hl,hcharts⟩ := hext _ ⟨dyadic_pos m,le_of_lt hsmall⟩ S hs hup'
  have hmetric := hnorm S hs X
  let Y := X.stage hd' hmetric
  have hlower : a*dyadic m ≤ Y.mesh.maxDiameter := by
    have hu : S.mesh.maxDiameter ≤ 2 * Y.mesh.maxDiameter := Y.maximum.1
    dsimp only [a]
    linarith only [hu,hlo']
  have hv' : C*dyadic m ≤ C/a*Y.mesh.maxDiameter := by
    calc
      _ = C/a*(a*dyadic m) := by rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower (div_pos hC ha).le
  refine ⟨Y,?_,hcharts,hmetric,fun x => (hval x).trans hv',hl,hfor Y,hinv Y hmetric⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hB x hx _ ((hval x).trans (le_of_lt hunit))

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
