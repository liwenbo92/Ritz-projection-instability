import RitzMain.Geometry.InterpolationEstimates
import RitzMain.Geometry.PhysicalInradius

/-! A shape bound for the derivatives of the actual physical barycentric coordinates. -/
set_option autoImplicit false
open Set Metric
open scoped BigOperators

namespace RitzMain.Geometry.AffineInterpolation

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem coord_le_one (b : AffineBasis ι ℝ E) {x : E}
    (hx : x ∈ convexHull ℝ (range b)) (i : ι) : b.coord i x ≤ 1 := by
  classical
  rw [← b.sum_coord_apply_eq_one x]
  exact Finset.single_le_sum (fun j _ => coord_nonneg b hx j) (Finset.mem_univ i)

/-- The oscillation of a barycentric coordinate on a contained ball bounds its
actual derivative by the inverse radius. -/
theorem coordDerivative_mul_radius_le_one (b : AffineBasis ι ℝ E) (i : ι)
    {c : E} {r : ℝ} (hr : 0 ≤ r)
    (hball : closedBall c r ⊆ convexHull ℝ (range b)) :
    ‖coordDerivative b i‖ * r ≤ 1 := by
  rcases hr.eq_or_lt with hr | hr
  · rw [← hr, mul_zero]
    exact zero_le_one
  apply (le_div_iff₀ hr).1
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ 1 / r)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := (r / ‖v‖) • v
  have hu : ‖u‖ = r := by
    change ‖(r / ‖v‖) • v‖ = r
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le hn.le),
      div_mul_cancel₀ _ hn.ne']
  have hc := hball (mem_closedBall_self hr.le)
  have hcu : u + c ∈ convexHull ℝ (range b) := by
    apply hball
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, hu]
  have ha : b.coord i (u + c) = coordDerivative b i u + b.coord i c := by
    simpa only [vadd_eq_add, coordDerivative_apply] using (b.coord i).map_vadd c u
  have hLu : ‖coordDerivative b i u‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [coord_nonneg b hcu i, coord_le_one b hc i]
    · linarith [coord_le_one b hcu i, coord_nonneg b hc i]
  change ‖coordDerivative b i ((r / ‖v‖) • v)‖ ≤ 1 at hLu
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le hn.le),
    div_mul_eq_mul_div] at hLu
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ hr).2
  rw [mul_comm]
  simpa only [one_mul] using ((div_le_iff₀ hn).1 hLu)

/-- The bound passes to the actual supremal physical inradius. -/
theorem coordDerivative_mul_physicalInradius_le_one (b : AffineBasis ι ℝ E) (i : ι) :
    ‖coordDerivative b i‖ * physicalInradius (convexHull ℝ (range b)) ≤ 1 := by
  rcases (norm_nonneg (coordDerivative b i)).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]
    exact zero_le_one
  rw [mul_comm]
  apply (le_div_iff₀ hpos).1
  apply csSup_le (inscribedRadii_nonempty
    ⟨b i, subset_convexHull ℝ (range b) ⟨i, rfl⟩⟩)
  rintro r ⟨hr, c, hball⟩
  exact (le_div_iff₀ hpos).2 (by simpa only [mul_comm] using
    coordDerivative_mul_radius_le_one b i hr hball)

/-- The actual diameter-to-inradius ratio controls the sum of barycentric
coordinate derivative norms times the local diameter. -/
theorem sum_coordDerivative_mul_diam_le_of_shape (b : AffineBasis ι ℝ E) {Γ : ℝ}
    (hr : 0 < physicalInradius (convexHull ℝ (range b)))
    (hshape : diam (convexHull ℝ (range b)) /
      physicalInradius (convexHull ℝ (range b)) ≤ Γ) :
    (∑ i, ‖coordDerivative b i‖) * diam (convexHull ℝ (range b)) ≤
      (Fintype.card ι : ℝ) * Γ := by
  classical
  have hdiam := (div_le_iff₀ hr).1 hshape
  have hΓ : 0 ≤ Γ := (div_nonneg Metric.diam_nonneg hr.le).trans hshape
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _i : ι, Γ := Finset.sum_le_sum fun i _ => calc
      _ ≤ ‖coordDerivative b i‖ * (Γ * physicalInradius (convexHull ℝ (range b))) :=
        mul_le_mul_of_nonneg_left hdiam (norm_nonneg _)
      _ = Γ * (‖coordDerivative b i‖ * physicalInradius (convexHull ℝ (range b))) := by ring
      _ ≤ Γ * 1 := mul_le_mul_of_nonneg_left
        (coordDerivative_mul_physicalInradius_le_one b i) hΓ
      _ = Γ := mul_one _
    _ = _ := by simp

end RitzMain.Geometry.AffineInterpolation
