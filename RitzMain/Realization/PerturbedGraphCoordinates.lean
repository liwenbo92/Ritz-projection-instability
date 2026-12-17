import RitzMain.Geometry.OneSidedDomain
import RitzMain.Geometry.NearIdentity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Contracting

/-! Physical orthogonal coordinates and quantitative inversion of a small
Lipschitz displacement. -/

set_option autoImplicit false
noncomputable section
open Set Metric InnerProductSpace
open scoped NNReal

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tangentProjection_lipschitz (n : E) (hn : ‖n‖ = 1) :
    LipschitzWith 1 (tangentProjection n hn) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact tangentProjection_norm_le n hn (x - y)

theorem abs_normalCoord_le (n : E) (hn : ‖n‖ = 1) (x : E) :
    |inner ℝ n x| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs, hn, one_mul] using norm_inner_le_norm (𝕜 := ℝ) n x

theorem normalCoord_lipschitz (n : E) (hn : ‖n‖ = 1) :
    LipschitzWith 1 (fun x : E => inner ℝ n x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm, ← inner_sub_right, NNReal.coe_one, one_mul]
  exact abs_normalCoord_le n hn (x - y)

@[simp] theorem tangentProjection_axis (n : E) (hn : ‖n‖ = 1) :
    tangentProjection n hn n = 0 := by
  apply Subtype.ext
  simpa only [tangentProjection_coe, ZeroMemClass.coe_zero, one_smul] using
    tangentPart_smul_self hn (1 : ℝ)

theorem tangentProjection_add_normal (n : E) (hn : ‖n‖ = 1) (x : E) :
    (tangentProjection n hn x : E) + (inner ℝ n x) • n = x := by
  rw [tangentProjection_coe, tangentPart, sub_add_cancel]

theorem norm_sq_eq_tangent_normal (n : E) (hn : ‖n‖ = 1) (x : E) :
    ‖x‖ ^ 2 = ‖tangentProjection n hn x‖ ^ 2 + (inner ℝ n x) ^ 2 := by
  conv_lhs => rw [← tangentProjection_add_normal n hn x]
  have horth : inner ℝ (tangentProjection n hn x : E) n = 0 := by
    rw [real_inner_comm]
    exact (tangentProjection n hn x).property
  rw [norm_add_sq_real, inner_smul_right, horth, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  change ‖(tangentProjection n hn x : E)‖ ^ 2 + 2 * (inner ℝ n x * 0) + (inner ℝ n x) ^ 2 =
    ‖(tangentProjection n hn x : E)‖ ^ 2 + (inner ℝ n x) ^ 2
  ring

def chartPoint (z n : E) (u : tangentSubspace n) (a : ℝ) : E := z + (u : E) + a • n

theorem chartPoint_sub_center (z n : E) (u : tangentSubspace n) (a : ℝ) :
    chartPoint z n u a - z = (u : E) + a • n := by
  unfold chartPoint
  abel

@[simp] theorem tangentProjection_chartPoint (z n : E) (hn : ‖n‖ = 1)
    (u : tangentSubspace n) (a : ℝ) :
    tangentProjection n hn (chartPoint z n u a - z) = u := by
  simp [chartPoint_sub_center]

@[simp] theorem normalCoord_chartPoint (z n : E) (hn : ‖n‖ = 1)
    (u : tangentSubspace n) (a : ℝ) :
    inner ℝ n (chartPoint z n u a - z) = a := by
  have hu : inner ℝ n (u : E) = 0 := u.property
  simp [chartPoint_sub_center, inner_add_right, inner_smul_right, hu, hn]

def graphParameterFactor (M : ℝ≥0) : ℝ≥0 := NNReal.sqrt (1 + M ^ 2)

theorem graphParameterFactor_sq (M : ℝ≥0) :
    (graphParameterFactor M : ℝ) ^ 2 = 1 + (M : ℝ) ^ 2 := by
  simp only [graphParameterFactor, Real.coe_sqrt, NNReal.coe_add, NNReal.coe_one, NNReal.coe_pow]
  exact Real.sq_sqrt (by positivity)

theorem one_le_graphParameterFactor (M : ℝ≥0) : 1 ≤ graphParameterFactor M := by
  change (1 : ℝ) ≤ (graphParameterFactor M : ℝ)
  apply (sq_le_sq₀ zero_le_one (graphParameterFactor M).coe_nonneg).mp
  rw [graphParameterFactor_sq]
  nlinarith [sq_nonneg (M : ℝ)]

theorem chartParameter_lipschitz (z n : E) (hn : ‖n‖ = 1)
    {h : tangentSubspace n → ℝ} {M : ℝ≥0} (hh : LipschitzWith M h) :
    LipschitzWith (graphParameterFactor M) (fun u => chartPoint z n u (h u)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  let a := chartPoint z n u (h u) - chartPoint z n v (h v)
  have ha : a = (chartPoint z n u (h u) - z) - (chartPoint z n v (h v) - z) := by
    dsimp only [a]
    abel
  have hp : tangentProjection n hn a = u - v := by
    rw [ha, map_sub, tangentProjection_chartPoint, tangentProjection_chartPoint]
  have hv : inner ℝ n a = h u - h v := by
    rw [ha, inner_sub_right, normalCoord_chartPoint z n hn, normalCoord_chartPoint z n hn]
  have hs := norm_sq_eq_tangent_normal n hn a
  rw [hp, hv] at hs
  have hl := hh.norm_sub_le u v
  rw [Real.norm_eq_abs] at hl
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hl
  rw [sq_abs, mul_pow] at hsq
  rw [dist_eq_norm, dist_eq_norm]
  change ‖a‖ ≤ (graphParameterFactor M : ℝ) * ‖u - v‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hs, mul_pow, graphParameterFactor_sq]
  nlinarith

section BanachShift

variable {Y : Type*} [NormedAddCommGroup Y]

theorem lower_norm_of_displacement {u v : Y} {c : ℝ} (h : ‖u - v‖ ≤ c * ‖v‖) :
    (1 - c) * ‖v‖ ≤ ‖u‖ := by
  have hv : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
    have hid : v = u - (u - v) := by abel
    conv_lhs => rw [hid]
    exact norm_sub_le _ _
  linarith

theorem norm_sub_le_shift {f : Y → Y} {c : ℝ≥0} (hf : LipschitzWith c f)
    (x y : Y) : (1 - (c : ℝ)) * ‖x - y‖ ≤ ‖(x + f x) - (y + f y)‖ := by
  apply lower_norm_of_displacement
  have he : (x + f x) - (y + f y) - (x - y) = f x - f y := by abel
  rw [he]
  exact hf.norm_sub_le _ _

/-- The inverse is obtained by Banach contraction, including the case of a
zero-dimensional tangential space. -/
theorem exists_lipschitz_shift_inverse [CompleteSpace Y] {f : Y → Y} {c : ℝ≥0}
    (hf : LipschitzWith c f) (hc : c < 1) :
    ∃ g : Y → Y, Function.LeftInverse g (fun x => x + f x) ∧
      Function.RightInverse g (fun x => x + f x) ∧ LipschitzWith (1 - c)⁻¹ g := by
  have hmap (y : Y) : ContractingWith c (fun x => y - f x) := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    rw [dist_eq_norm, dist_eq_norm]
    have he : (y - f a) - (y - f b) = f b - f a := by abel
    rw [he, norm_sub_rev]
    exact hf.norm_sub_le _ _
  let g (y : Y) := ContractingWith.fixedPoint (fun x => y - f x) (hmap y)
  have hright (y : Y) : g y + f (g y) = y := by
    have he : y - f (g y) = g y := (hmap y).fixedPoint_isFixedPt
    calc
      g y + f (g y) = (y - f (g y)) + f (g y) := congrArg (fun u : Y => u + f (g y)) he.symm
      _ = y := sub_add_cancel _ _
  have hpos : 0 < 1 - (c : ℝ) := sub_pos.mpr hc
  have hinj : Function.Injective (fun x => x + f x) := by
    intro x y hxy
    change x + f x = y + f y at hxy
    have hs := norm_sub_le_shift hf x y
    rw [hxy, sub_self, norm_zero] at hs
    have hn : ‖x - y‖ ≤ 0 := by
      apply (mul_le_mul_iff_right₀ hpos).mp
      simpa only [zero_mul, mul_comm] using hs
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
  refine ⟨g, fun x => hinj (hright _), hright, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_sub hc.le, NNReal.coe_one, inv_mul_eq_div]
  apply (le_div_iff₀ hpos).mpr
  simpa only [hright, mul_comm] using norm_sub_le_shift hf (g x) (g y)

end BanachShift

end RitzMain.Geometry
