import RitzMain.Realization.PhysicalNodalGluing
import RitzMain.Geometry.NearIdentity
import RitzMain.Geometry.NormalizedHostCompactness

/-! Quantitative nodal displacements controlled by actual physical inballs. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Geometry.AffineInterpolation
open Set Metric
open scoped NNReal

variable {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]

theorem nodalDerivative_le_of_closedBall (b : AffineBasis ι ℝ X) (u : ι → Y)
    {z : X} {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hBall : closedBall z r ⊆ convexHull ℝ (range b)) (hu : ∀ i, ‖u i‖ ≤ A) :
    ‖nodalDerivative b u‖ ≤ 2 * A / r := by
  let L := nodalDerivative b u
  apply L.opNorm_le_bound (by positivity)
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have hwPos := norm_pos_iff.mpr hw
  let a := r / ‖w‖
  have ha : 0 < a := div_pos hr hwPos
  let y := z + a • w
  have hyz : y - z = a • w := by simp [y]
  have hy : y ∈ closedBall z r := by
    rw [mem_closedBall, dist_eq_norm, hyz, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (div_mul_cancel₀ r hwPos.ne').le
  have hz : z ∈ closedBall z r := mem_closedBall_self hr.le
  have hdiff : L (a • w) = nodal b u y - nodal b u z := by
    rw [← hyz]
    exact (nodal b u).linearMap_vsub y z
  have hNorm : a * ‖L w‖ ≤ 2 * A := by
    calc
      _ = ‖L (a • w)‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      _ = ‖nodal b u y - nodal b u z‖ := by rw [hdiff]
      _ ≤ ‖nodal b u y‖ + ‖nodal b u z‖ := norm_sub_le _ _
      _ ≤ 2 * A := by
        linarith [nodal_norm_le b u (hBall hy) hu, nodal_norm_le b u (hBall hz) hu]
  change ‖L w‖ ≤ 2 * A / r * ‖w‖
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr).mpr
  have h := (div_le_iff₀ hwPos).mp (show r * ‖L w‖ / ‖w‖ ≤ 2 * A by
    simpa only [a, div_mul_eq_mul_div] using hNorm)
  simpa only [mul_comm r] using h

omit [FiniteDimensional ℝ X] in
theorem continuousAffine_lipschitzWith_of_norm_le (a : X →ᴬ[ℝ] Y) {C : ℝ≥0}
    (hC : ‖a.contLinear‖ ≤ C) : LipschitzWith C (a : X → Y) := by
  rw [a.decomp]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Pi.add_apply, Function.const_apply, dist_add_right]
  exact (a.contLinear.lipschitz.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right hC dist_nonneg)

end RitzMain.Geometry.AffineInterpolation

namespace RitzMain.Geometry
open Set Metric
open scoped NNReal

theorem finiteMetricSelection_lipschitzOn_convex {X Y ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MetricSpace Y] [Finite ι] {S : Set X}
    {f : X → Y} {a : ι → X → Y} {K : ℝ≥0}
    (hS : Convex ℝ S) (hf : ContinuousOn f S) (ha : ∀ i, LipschitzWith K (a i))
    (hsel : ∀ x ∈ S, ∃ i, f x = a i x) : LipschitzOnWith K f S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hLip : LipschitzWith (1 : ℝ≥0) (fun z : Y => dist z (f y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa only [NNReal.coe_one, one_mul] using (dist_dist_dist_le_left u v (f y))
  have hs : LipschitzOnWith K (fun z => dist (f z) (f y)) S :=
    Suspension.finiteScalarSelection_lipschitzOn_convex
      (a := fun i z => dist (a i z) (f y)) hS (hLip.continuous.comp_continuousOn hf)
      (fun i => by simpa only [one_mul, Function.comp_def] using hLip.comp (ha i))
      (fun z hz => let ⟨i, he⟩ := hsel z hz; ⟨i, by rw [he]⟩)
  simpa only [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hs.dist_le_mul x hx y hy

end RitzMain.Geometry
