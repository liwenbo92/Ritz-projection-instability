import Ritz71.Core.RationalGeometry
import Ritz71.Core.TriangleMetric

noncomputable section
namespace Ritz71
open scoped RealInnerProductSpace

/-- Twice the signed coordinate area in the fixed Euclidean realization. -/
def planarDet (a b c : E2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem affineIndependent_of_planarDet (p : Fin 3 → E2)
    (hp : planarDet (p 0) (p 1) (p 2) ≠ 0) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
  have hx := congrArg (fun x : E2 => x 0) hv
  have hy := congrArg (fun x : E2 => x 1) hv
  simp only [Fin.sum_univ_three] at hw hv
  simp [Fin.sum_univ_three] at hx hy
  have hx' : w 1 * (p 1 0 - p 0 0) + w 2 * (p 2 0 - p 0 0) = 0 := by
    linear_combination hx - p 0 0 * hw
  have hy' : w 1 * (p 1 1 - p 0 1) + w 2 * (p 2 1 - p 0 1) = 0 := by
    linear_combination hy - p 0 1 * hw
  have h1 : w 1 * planarDet (p 0) (p 1) (p 2) = 0 := by
    unfold planarDet
    linear_combination (p 2 1 - p 0 1) * hx' - (p 2 0 - p 0 0) * hy'
  have h2 : w 2 * planarDet (p 0) (p 1) (p 2) = 0 := by
    unfold planarDet
    linear_combination (p 1 0 - p 0 0) * hy' - (p 1 1 - p 0 1) * hx'
  have hw1 := (mul_eq_zero.mp h1).resolve_right hp
  have hw2 := (mul_eq_zero.mp h2).resolve_right hp
  intro i
  fin_cases i <;> simp_all

theorem norm_sq_coords (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simpa [Fin.sum_univ_two, Real.norm_eq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) v

theorem inner_coords (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Base times altitude equals the absolute coordinate determinant. The foot is
characterized by the two actual Euclidean perpendicularity equations. -/
theorem planarDet_abs_eq_base_mul_altitude (a b c q : E2) (ha : a ≠ q)
    (hb : ⟪b - q, a - q⟫ = 0) (hc : ⟪c - q, a - q⟫ = 0) :
    |planarDet a b c| = dist b c * dist a q := by
  let u := a - q
  let v := b - q
  let w := c - q
  have hu : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_coords]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha))
  have hb' : v 0 * u 0 + v 1 * u 1 = 0 := by simpa [u, v, inner_coords] using hb
  have hc' : w 0 * u 0 + w 1 * u 1 = 0 := by simpa [u, w, inner_coords] using hc
  have hcolprod : (v 0 * w 1 - v 1 * w 0) * (u 0 ^ 2 + u 1 ^ 2) = 0 := by
    linear_combination (u 0 * w 1 - u 1 * w 0) * hb' -
      (u 0 * v 1 - u 1 * v 0) * hc'
  have hcol := (mul_eq_zero.mp hcolprod).resolve_right hu
  have hedge : (v 0 - w 0) * u 0 + (v 1 - w 1) * u 1 = 0 := by
    linear_combination hb' - hc'
  have hd : planarDet a b c = (v 1 - w 1) * u 0 - (v 0 - w 0) * u 1 := by
    dsimp [planarDet, u, v, w] at *
    linear_combination hcol
  apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg dist_nonneg dist_nonneg)).mp
  rw [sq_abs, hd, mul_pow, dist_eq_norm, dist_eq_norm, norm_sq_coords, norm_sq_coords]
  change _ = ((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2) *
    ((a 0 - q 0) ^ 2 + (a 1 - q 1) ^ 2)
  have he0 : b 0 - c 0 = v 0 - w 0 := by dsimp [v, w]; simp
  have he1 : b 1 - c 1 = v 1 - w 1 := by dsimp [v, w]; simp
  change _ = ((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2) * (u 0 ^ 2 + u 1 ^ 2)
  rw [he0, he1]
  nlinarith [sq_nonneg ((v 0 - w 0) * u 0 + (v 1 - w 1) * u 1)]

theorem simplex_base_mul_height (s : Affine.Simplex ℝ E2 2)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) :
    |planarDet (s.points i) (s.points j) (s.points k)| =
      dist (s.points j) (s.points k) * s.height i := by
  exact planarDet_abs_eq_base_mul_altitude _ _ _ _ (s.ne_altitudeFoot i)
    (s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij)
    (s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hik)

theorem planarDet_cyclic (a b c : E2) : planarDet b c a = planarDet a b c := by
  unfold planarDet
  ring

namespace QTriangle

theorem determinant_real (T : QTriangle) :
    (T.determinant : ℝ) = planarDet (T.points 0) (T.points 1) (T.points 2) := by
  simp [determinant, planarDet, points]

theorem affineIndependent (T : QTriangle) (hT : T.Nondegenerate) :
    AffineIndependent ℝ T.points := by
  apply affineIndependent_of_planarDet
  rw [← T.determinant_real]
  exact_mod_cast hT

/-- Canonical nondegenerate simplex with exactly the raw rational vertices. -/
def simplex (T : QTriangle) (hT : T.Nondegenerate) : Affine.Simplex ℝ E2 2 :=
  ⟨T.points, T.affineIndependent hT⟩

@[simp] theorem simplex_points (T : QTriangle) (hT : T.Nondegenerate) :
    (T.simplex hT).points = T.points := rfl

/-- The QTriangle metric radius is the canonical simplex radius; no new radius definition
replaces the actual metric-ball supremum. -/
theorem metricInradius_eq_simplex (T : QTriangle) (hT : T.Nondegenerate) :
    T.metricInradius = (T.simplex hT).inradius :=
  TriangleMetric.metricInradius_triangle (T.simplex hT)

theorem metricInradius_pos (T : QTriangle) (hT : T.Nondegenerate) :
    0 < T.metricInradius := by
  rw [T.metricInradius_eq_simplex hT]
  exact (T.simplex hT).inradius_pos

theorem metricInradius_eq_inv_sum_height (T : QTriangle) (hT : T.Nondegenerate) :
    T.metricInradius = (∑ i, ((T.simplex hT).height i)⁻¹)⁻¹ :=
  TriangleMetric.metricInradius_triangle_eq_inv_sum_height (T.simplex hT)

/-- Perimeter uses the three genuine Euclidean edge lengths. -/
def perimeter (T : QTriangle) : ℝ :=
  dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) +
    dist (T.points 2) (T.points 0)

/-- Absolute determinant area in the fixed Euclidean coordinate frame. -/
def coordinateArea (T : QTriangle) : ℝ := |(T.determinant : ℝ)| / 2

/-- Exact conversion from the metric ball supremum to the determinant/perimeter
formula. Both the metric and the rational raw-coordinate sides are independently defined. -/
theorem metricInradius_eq_abs_det_div_perimeter (T : QTriangle) (hT : T.Nondegenerate) :
    T.metricInradius = |(T.determinant : ℝ)| / T.perimeter := by
  let s := T.simplex hT
  have hA : |(T.determinant : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hT)
  have h0 : |(T.determinant : ℝ)| = dist (T.points 1) (T.points 2) * s.height 0 := by
    rw [T.determinant_real]
    exact simplex_base_mul_height s 0 1 2 (by decide) (by decide)
  have h1 : |(T.determinant : ℝ)| = dist (T.points 2) (T.points 0) * s.height 1 := by
    rw [T.determinant_real, ← planarDet_cyclic]
    exact simplex_base_mul_height s 1 2 0 (by decide) (by decide)
  have h2 : |(T.determinant : ℝ)| = dist (T.points 0) (T.points 1) * s.height 2 := by
    rw [T.determinant_real, ← planarDet_cyclic, ← planarDet_cyclic]
    exact simplex_base_mul_height s 2 0 1 (by decide) (by decide)
  have hi {i : Fin 3} {b : ℝ} (h : |(T.determinant : ℝ)| = b * s.height i) :
      (s.height i)⁻¹ = b / |(T.determinant : ℝ)| := by
    apply (eq_div_iff hA).mpr
    rw [h]
    field_simp
  have hs : (∑ i, (s.height i)⁻¹) = T.perimeter / |(T.determinant : ℝ)| := by
    rw [Fin.sum_univ_three, hi h0, hi h1, hi h2]
    unfold perimeter
    ring
  rw [T.metricInradius_eq_inv_sum_height hT]
  change (∑ i, (s.height i)⁻¹)⁻¹ = _
  rw [hs, inv_div]

theorem metricInradius_eq_two_coordinateArea_div_perimeter
    (T : QTriangle) (hT : T.Nondegenerate) :
    T.metricInradius = 2 * T.coordinateArea / T.perimeter := by
  rw [T.metricInradius_eq_abs_det_div_perimeter hT]
  unfold coordinateArea
  ring

/-- Genuine opposite-edge lengths, indexed opposite vertices 0, 1, 2. -/
def edgeLength (T : QTriangle) : Fin 3 → ℝ :=
  ![dist (T.points 1) (T.points 2), dist (T.points 2) (T.points 0),
    dist (T.points 0) (T.points 1)]

def rationalSqDist (p q : QPoint) : ℚ := (p.1 - q.1)^2 + (p.2 - q.2)^2

/-- Raw rational squared edge lengths in the same opposite-vertex order. -/
def edgeSq (T : QTriangle) : Fin 3 → ℚ :=
  ![rationalSqDist (T.vertices 1) (T.vertices 2),
    rationalSqDist (T.vertices 2) (T.vertices 0),
    rationalSqDist (T.vertices 0) (T.vertices 1)]

theorem edgeLength_nonneg (T : QTriangle) (i : Fin 3) : 0 ≤ T.edgeLength i := by
  fin_cases i <;> exact dist_nonneg

theorem edgeLength_sq (T : QTriangle) (i : Fin 3) :
    T.edgeLength i ^ 2 = (T.edgeSq i : ℝ) := by
  fin_cases i <;>
    simp [edgeLength, edgeSq, rationalSqDist, dist_eq_norm, norm_sq_coords, points]

theorem perimeter_eq_sum_edgeLength (T : QTriangle) : T.perimeter = ∑ i, T.edgeLength i := by
  simp [perimeter, edgeLength, Fin.sum_univ_three]
  ring

theorem diameter_eq_max_edgeLength (T : QTriangle) :
    T.diameter = max (T.edgeLength 0) (max (T.edgeLength 1) (T.edgeLength 2)) := by
  rw [diameter, carrier, convexHull_diam]
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le
      (le_trans (T.edgeLength_nonneg 0) (le_max_left _ _))
    rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [edgeLength, dist_comm, dist_nonneg]
    all_goals exact Or.inr (Or.inr (le_of_eq (dist_comm _ _)))
  · have hb := (Set.finite_range T.points).isBounded
    have h (i j : Fin 3) : dist (T.points i) (T.points j) ≤ Metric.diam (Set.range T.points) :=
      Metric.dist_le_diam_of_mem hb (Set.mem_range_self i) (Set.mem_range_self j)
    exact max_le (h 1 2) (max_le (h 2 0) (h 0 1))

theorem diameter_sq_le_of_edgeLength_sq_le (T : QTriangle) {a : ℝ}
    (ha : ∀ i, T.edgeLength i ^ 2 ≤ a) : T.diameter ^ 2 ≤ a := by
  rw [T.diameter_eq_max_edgeLength]
  rcases le_total (T.edgeLength 1) (T.edgeLength 2) with h | h
  · rw [max_eq_right h]
    rcases le_total (T.edgeLength 0) (T.edgeLength 2) with h' | h'
    · rw [max_eq_right h']; exact ha 2
    · rw [max_eq_left h']; exact ha 0
  · rw [max_eq_left h]
    rcases le_total (T.edgeLength 0) (T.edgeLength 1) with h' | h'
    · rw [max_eq_right h']; exact ha 1
    · rw [max_eq_left h']; exact ha 0

/-- A rational-friendly certificate for genuine Euclidean shape regularity.
Every side and both radius/diameter definitions in the conclusion are metric. -/
theorem shapeRatio_le_of_sq_bounds (T : QTriangle) (hT : T.Nondegenerate)
    (a : ℝ) (u : Fin 3 → ℝ) (ha : ∀ i, T.edgeLength i ^ 2 ≤ a)
    (hu : ∀ i, 0 ≤ u i) (hsq : ∀ i, a * T.edgeLength i ^ 2 ≤ u i ^ 2) :
    T.diameter / T.metricInradius ≤ (∑ i, u i) / |(T.determinant : ℝ)| := by
  have hd := T.diameter_sq_le_of_edgeLength_sq_le ha
  have hprod (i : Fin 3) : T.diameter * T.edgeLength i ≤ u i := by
    apply (sq_le_sq₀ (mul_nonneg Metric.diam_nonneg (T.edgeLength_nonneg i)) (hu i)).mp
    calc
      (T.diameter * T.edgeLength i)^2 = T.diameter^2 * T.edgeLength i^2 := mul_pow _ _ _
      _ ≤ a * T.edgeLength i^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      _ ≤ u i^2 := hsq i
  rw [T.metricInradius_eq_abs_det_div_perimeter hT, div_div_eq_mul_div,
    T.perimeter_eq_sum_edgeLength, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hprod i)) (abs_nonneg _)

/-- Entirely rational input interface for the preceding metric theorem. -/
theorem shapeRatio_le_of_rational_sq_bounds (T : QTriangle) (hT : T.Nondegenerate)
    (a : ℚ) (u : Fin 3 → ℚ) (ha : ∀ i, T.edgeSq i ≤ a)
    (hu : ∀ i, 0 ≤ u i) (hsq : ∀ i, a * T.edgeSq i ≤ u i ^ 2) :
    T.diameter / T.metricInradius ≤ ((∑ i, u i : ℚ) : ℝ) / |(T.determinant : ℝ)| := by
  push_cast
  apply T.shapeRatio_le_of_sq_bounds hT (a : ℝ) (fun i => (u i : ℝ))
  · intro i
    rw [T.edgeLength_sq]
    exact_mod_cast ha i
  · intro i
    exact_mod_cast hu i
  · intro i
    rw [T.edgeLength_sq]
    exact_mod_cast hsq i

end QTriangle
end Ritz71
