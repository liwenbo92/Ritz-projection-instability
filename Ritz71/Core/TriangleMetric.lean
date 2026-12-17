import Mathlib

noncomputable section
namespace Ritz71.TriangleMetric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Nonnegative radii of actual open metric balls contained in a set. -/
def ballRadii (S : Set E) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ c : E, Metric.ball c r ⊆ S}

/-- The metric inradius. For the sets used below its supremum is attained. -/
def metricInradius (S : Set E) : ℝ := sSup (ballRadii S)

/-- Halfspaces with unit inward normals and common signed distance from `c`.
Normalization is a hypothesis of the metric theorems, not part of this definition. -/
def supportedCarrier (n : ι → E) (c : E) (r : ℝ) : Set E :=
  {x | ∀ i, -r ≤ ⟪n i, x - c⟫}

omit [Fintype ι] in
theorem closedBall_subset_supportedCarrier (n : ι → E) (c : E) (r : ℝ)
    (hn : ∀ i, ‖n i‖ = 1) :
    Metric.closedBall c r ⊆ supportedCarrier n c r := by
  intro x hx i
  have hx' : ‖x - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have h := abs_real_inner_le_norm (n i) (x - c)
  rw [hn i, one_mul] at h
  exact (neg_le_of_abs_le h).trans' (neg_le_neg hx')

omit [Fintype ι] in
theorem ball_subset_supportedCarrier (n : ι → E) (c : E) (r : ℝ)
    (hn : ∀ i, ‖n i‖ = 1) :
    Metric.ball c r ⊆ supportedCarrier n c r :=
  Metric.ball_subset_closedBall.trans (closedBall_subset_supportedCarrier n c r hn)

/-- A balanced weighted family of unit normals bounds every contained ball.
The center of the competing ball is arbitrary. -/
theorem radius_le_of_ball_subset (n : ι → E) (w : ι → ℝ) (c : E) (r : ℝ)
    (hr : 0 ≤ r) (hn : ∀ i, ‖n i‖ = 1) (hw : ∀ i, 0 ≤ w i)
    (hws : ∑ i, w i = 1) (hbalance : ∑ i, w i • n i = 0)
    (x : E) (R : ℝ) (hball : Metric.ball x R ⊆ supportedCarrier n c r) :
    R ≤ r := by
  by_contra h
  have hR : r < R := lt_of_not_ge h
  let t : ℝ := (r + R) / 2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have htr : r < t := by dsimp [t]; linarith
  have htR : t < R := by dsimp [t]; linarith
  have hi (i : ι) : t ≤ r + ⟪n i, x - c⟫ := by
    have hy : x - t • n i ∈ Metric.ball x R := by
      rw [Metric.mem_ball, dist_eq_norm]
      have he : x - t • n i - x = -(t • n i) := by abel
      rw [he, norm_neg, norm_smul, hn i, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
      exact htR
    have hz := hball hy i
    have he : x - t • n i - c = (x - c) - t • n i := by abel
    change -r ≤ ⟪n i, x - t • n i - c⟫ at hz
    rw [he, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn i] at hz
    norm_num at hz
    linarith
  have hsum : (∑ i, w i * t) ≤ ∑ i, w i * (r + ⟪n i, x - c⟫) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i)
  have hinner : ∑ i, w i * ⟪n i, x - c⟫ = 0 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner, hbalance, inner_zero_left]
  simp_rw [mul_add] at hsum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hws, hinner] at hsum
  linarith

/-- The common supporting distance is the greatest radius of a contained open ball. -/
theorem isGreatest_ballRadii_supportedCarrier (n : ι → E) (w : ι → ℝ)
    (c : E) (r : ℝ) (hr : 0 ≤ r) (hn : ∀ i, ‖n i‖ = 1)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hbalance : ∑ i, w i • n i = 0) :
    IsGreatest (ballRadii (supportedCarrier n c r)) r := by
  refine ⟨⟨hr, c, ball_subset_supportedCarrier n c r hn⟩, ?_⟩
  rintro R ⟨_, x, hx⟩
  exact radius_le_of_ball_subset n w c r hr hn hw hws hbalance x R hx

/-- Exact equality with the genuine metric inradius, obtained from ball containment
and an upper bound for every competing ball. -/
theorem metricInradius_supportedCarrier (n : ι → E) (w : ι → ℝ)
    (c : E) (r : ℝ) (hr : 0 ≤ r) (hn : ∀ i, ‖n i‖ = 1)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hbalance : ∑ i, w i • n i = 0) :
    metricInradius (supportedCarrier n c r) = r :=
  (isGreatest_ballRadii_supportedCarrier n w c r hr hn hw hws hbalance).csSup_eq

section Simplex
variable {d : ℕ} [NeZero d]

def simplexNormal (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) : E :=
  NormedSpace.normalize (s.points i - s.altitudeFoot i)

theorem simplexNormal_norm (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    ‖simplexNormal s i‖ = 1 := by
  apply NormedSpace.norm_normalize
  exact sub_ne_zero.mpr (s.ne_altitudeFoot i)

theorem simplex_signedInfDist_eq_inner (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (x : E) :
    s.signedInfDist i x = ⟪simplexNormal s i, x - s.altitudeFoot i⟫ := by
  rw [Affine.Simplex.signedInfDist,
    AffineSubspace.signedInfDist_eq_signedDist_of_mem
      (s.altitudeFoot_mem_affineSpan_image_compl i)]
  simp only [signedDist_apply_apply, simplexNormal,
    Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan,
    Affine.Simplex.range_faceOpposite_points, vsub_eq_sub]

theorem simplexNormal_eq (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    simplexNormal s i = (s.height i)⁻¹ • (s.points i - s.altitudeFoot i) := by
  simp [simplexNormal, NormedSpace.normalize, Affine.Simplex.height, dist_eq_norm]

theorem simplexNormal_balance (s : Affine.Simplex ℝ E d) :
    ∑ i, s.excenterWeights ∅ i • simplexNormal s i = 0 := by
  simp_rw [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
    Affine.Simplex.excenterWeightsUnnorm_empty_apply, simplexNormal_eq, smul_smul]
  have he (i : Fin (d + 1)) :
      ((∑ j, (s.height j)⁻¹)⁻¹ * (s.height i)⁻¹ * (s.height i)⁻¹) =
      (∑ j, (s.height j)⁻¹)⁻¹ * ((s.height i)⁻¹ ^ 2) := by ring
  simp_rw [he, ← smul_smul]
  rw [← Finset.smul_sum]
  simpa only [vsub_eq_sub, smul_zero] using
    congrArg (fun v : E => (∑ j, (s.height j)⁻¹)⁻¹ • v)
      s.sum_inv_height_sq_smul_vsub_eq_zero

/-- Full-dimensional simplex membership is equivalent to nonnegative signed
supporting-face distances. -/
theorem simplex_mem_convexHull_iff (s : Affine.Simplex ℝ E d)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) (x : E) :
    x ∈ convexHull ℝ (Set.range s.points) ↔ ∀ i, 0 ≤ s.signedInfDist i x := by
  have hx : x ∈ affineSpan ℝ (Set.range s.points) := by rw [hspan]; trivial
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
  rw [s.convexHull_eq_closedInterior,
    Affine.Simplex.affineCombination_mem_closedInterior_iff hw]
  have he (i : Fin (d + 1)) :
      s.signedInfDist i (Finset.univ.affineCombination ℝ s.points w) = w i * s.height i := by
    rw [s.signedInfDist_affineCombination i hw]
    simp only [Affine.Simplex.height, Affine.Simplex.altitudeFoot, dist_eq_norm, vsub_eq_sub]
  simp_rw [he, mul_nonneg_iff_of_pos_right (s.height_pos _)]
  constructor
  · exact fun h i => (h i).1
  · intro h i
    refine ⟨h i, ?_⟩
    rw [← hw]
    exact Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

theorem simplex_convexHull_eq_supportedCarrier (s : Affine.Simplex ℝ E d)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) :
    convexHull ℝ (Set.range s.points) =
      supportedCarrier (simplexNormal s) s.incenter s.inradius := by
  ext x
  rw [simplex_mem_convexHull_iff s hspan]
  change (∀ i, 0 ≤ s.signedInfDist i x) ↔
    ∀ i, -s.inradius ≤ ⟪simplexNormal s i, x - s.incenter⟫
  have he (i : Fin (d + 1)) :
      s.signedInfDist i x = ⟪simplexNormal s i, x - s.incenter⟫ + s.inradius := by
    rw [← s.signedInfDist_incenter i, simplex_signedInfDist_eq_inner,
      simplex_signedInfDist_eq_inner, ← inner_add_right]
    congr 1
    abel
  simp_rw [he]
  constructor <;> intro h i <;> have hi := h i <;> linarith

/-- Mathlib's simplex inradius equals the supremum of radii of actual Euclidean
balls in its vertex convex hull. Full dimensionality is necessary in the ambient space. -/
theorem metricInradius_simplex (s : Affine.Simplex ℝ E d)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) :
    metricInradius (convexHull ℝ (Set.range s.points)) = s.inradius := by
  rw [simplex_convexHull_eq_supportedCarrier s hspan]
  exact metricInradius_supportedCarrier _ (s.excenterWeights ∅) _ _
    s.inradius_pos.le (simplexNormal_norm s)
    (fun i => (s.excenterWeights_empty_pos i).le)
    s.excenterExists_empty.sum_excenterWeights_eq_one (simplexNormal_balance s)

theorem metricInradius_simplex_eq_inv_sum_height (s : Affine.Simplex ℝ E d)
    (hspan : affineSpan ℝ (Set.range s.points) = ⊤) :
    metricInradius (convexHull ℝ (Set.range s.points)) = (∑ i, (s.height i)⁻¹)⁻¹ := by
  rw [metricInradius_simplex s hspan, s.inradius_eq_abs_inv_sum]
  simp_rw [Affine.Simplex.excenterWeightsUnnorm_empty_apply]
  exact abs_of_pos (inv_pos.mpr (by
    simpa only [Affine.Simplex.excenterWeightsUnnorm_empty_apply] using
      s.sum_excenterWeightsUnnorm_empty_pos))

end Simplex

/-- Every nondegenerate triangle in the Euclidean plane has exactly its canonical
simplex inradius as greatest contained-ball radius. No additional geometry hypothesis. -/
theorem metricInradius_triangle (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
    metricInradius (convexHull ℝ (Set.range s.points)) = s.inradius := by
  apply metricInradius_simplex
  apply s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  simp

theorem metricInradius_triangle_eq_inv_sum_height
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) :
    metricInradius (convexHull ℝ (Set.range s.points)) = (∑ i, (s.height i)⁻¹)⁻¹ := by
  apply metricInradius_simplex_eq_inv_sum_height
  apply s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  simp

end Ritz71.TriangleMetric
