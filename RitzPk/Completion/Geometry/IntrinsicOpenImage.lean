import RitzPk.Completion.Geometry.IntrinsicPushforward
import RitzPk.Completion.Geometry.IntrinsicBallCover

/-!
# Interior mapping for the original bi-Lipschitz charts

The density has unit modulus on the entire closed image. At a vanishing
Jacobian choose the positive sign, since change of variables already
multiplies this value by zero. Distributional constancy on a target ball
and the inverse null-set bound exclude a hole in that ball. This avoids
any face incidence, extension homeomorphism or orientation hypothesis.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Intrinsic
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Distributions Topology BigOperators

variable {d : ℕ}

def chartOrientation (T : MappedCell d) (y : E d) : ℝ :=
  if (fderiv ℝ T.forward (T.inverse y)).det < 0 then -1 else 1

def chartDensity (T : MappedCell d) : E d → ℝ := T.cell.indicator (chartOrientation T)

theorem chartOrientation_norm (T : MappedCell d) (y : E d) :
    ‖chartOrientation T y‖ = 1 := by
  unfold chartOrientation
  split <;> simp

theorem chartOrientation_measurable (T : MappedCell d) : Measurable (chartOrientation T) := by
  have hm := ContinuousLinearMap.continuous_det.measurable.comp
    ((measurable_fderiv ℝ T.forward).comp T.inverseMeasurable)
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const

theorem density_product (T : MappedCell d) (f : E d → ℝ) :
    (fun y => chartDensity T y * f y) =
    T.cell.indicator (fun y => chartOrientation T y * f y) := by
  funext y
  by_cases hy : y ∈ T.cell <;> simp [chartDensity,hy]

theorem density_product_integrable (T : MappedCell d) {f : E d → ℝ} (hf : Continuous f) :
    Integrable (fun y => chartDensity T y * f y) volume := by
  rw [density_product]
  apply IntegrableOn.integrable_indicator _ T.compactCell.measurableSet
  have hi : IntegrableOn f T.cell volume := hf.continuousOn.integrableOn_compact T.compactCell
  refine Integrable.mono hi ((chartOrientation_measurable T).mul hf.measurable).aestronglyMeasurable ?_
  exact ae_of_all _ (fun y => by simp only [norm_mul,chartOrientation_norm,one_mul,le_refl])

theorem chartDensity_integrable (T : MappedCell d) : Integrable (chartDensity T) volume := by
  simpa using density_product_integrable T (f := fun _ => 1) continuous_const

theorem integral_density (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (hconv : Convex ℝ T.refCell) (f : E d → ℝ) :
    (∫ y, chartDensity T y * f y) =
    ∫ x in T.refCell, f (T.forward x) * (fderiv ℝ T.forward x).det := by
  rw [density_product,integral_indicator T.compactCell.measurableSet]
  have hm := (Host.chart_ref_compact T).measurableSet
  have he := Host.closedCell_integral_image T hL hconv hm (Subset.rfl)
    (fun y => chartOrientation T y * f y)
  rw [Host.chart_forward_image] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [smul_eq_mul,chartOrientation,T.leftInverse hx]
  by_cases h : (fderiv ℝ T.forward x).det < 0
  · rw [if_pos h,abs_of_neg h]
    ring
  · rw [if_neg h,abs_of_nonneg (le_of_not_gt h)]
    ring

theorem chartDensity_weak (hd : 2 ≤ d) (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (hconv : Convex ℝ T.refCell)
    {p : E d} (hp : p ∈ interior T.refCell) {r : ℝ}
    (hrK : closedBall p r ⊆ interior T.refCell)
    (φ : TestFunction (⟨ball (T.forward p) (r/L),isOpen_ball⟩ :
       TopologicalSpace.Opens (E d)) ℝ ⊤) (a : E d) :
    (∫ y, chartDensity T y * fderiv ℝ (φ : E d → ℝ) y a) = 0 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let D := fderiv ℝ (φ : E d → ℝ)
  let F := fun (i : Fin d) (y : E d) => chartDensity T y * D y (b i)
  have hzero (i : Fin d) : (∫ y, F i y) = 0 :=
    (integral_density T hL hconv (fun y => D y (b i))).trans
      (integral_chart_row hd T hL hconv hp hrK φ b i)
  have hi (i : Fin d) : Integrable (F i) volume :=
    density_product_integrable T (f := fun y => D y (b i))
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have he (y : E d) : chartDensity T y * D y a = ∑ i, b.repr a i * F i y := by
    conv_lhs => rw [← b.sum_repr a]
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    exact mul_left_comm _ _ _
  calc
    _ = ∫ y, ∑ i, b.repr a i * F i y := integral_congr_ae (ae_of_all _ he)
    _ = ∑ i, ∫ y, b.repr a i * F i y :=
      integral_finsetSum Finset.univ (fun i _ => (hi i).const_mul _)
    _ = 0 := by simp_rw [integral_const_mul,hzero,mul_zero,Finset.sum_const_zero]

/-- No smoothness except the closed-cell metric inequalities is needed.
The reference boundary is null by convexity. -/
theorem maps_reference_interior (hd : 2 ≤ d) (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (hconv : Convex ℝ T.refCell) :
    MapsTo T.forward (interior T.refCell) (interior T.cell) := by
  intro p hp
  obtain ⟨r,hr,hrK⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hp)
  have hpos := div_pos hr hL.1
  have hin : ∀ᶠ z in 𝓝 p, chartDensity T (T.forward z) ≠ 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with z hz
    rw [chartDensity,indicator_of_mem (T.mapsForward hz)]
    intro hzero
    have he := chartOrientation_norm T (T.forward z)
    rw [hzero,norm_zero] at he
    exact zero_ne_one he
  have hout : ∀ y, y ∉ T.cell → chartDensity T y = 0 :=
    fun _ hy => indicator_of_notMem hy _
  have hball := chart_ball_of_test T hL p hp hpos (chartDensity T)
    (chartDensity_integrable T) hin hout (chartDensity_weak hd T hL hconv hp hrK)
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hpos) hball)

end RitzPk.Completion.Geometry.Intrinsic
