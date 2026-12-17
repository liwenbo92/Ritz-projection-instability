import RitzMain.Geometry.AffineImageBounds
import RitzMain.Geometry.ReferenceSimplexBounds
import RitzMain.Geometry.ReferenceSimplexInradius
import RitzMain.Geometry.PhysicalInradius

/-!
Genuine physical diameter and inradius-ratio bounds for affine image simplices.
Reference balls and finite-family size constants are constructed, then carried
by an actual invertible affine map with uniform two-sided norm bounds. The
radius in the shape ratio is the supremum over all actual contained balls.
No mesh covering, face compatibility or global nonoverlap is claimed.
-/

set_option autoImplicit false
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry
open AffineInterpolation
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]

theorem exists_finite_reference_affine_shape_constants
    (bases : κ → AffineBasis ι ℝ E) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ a₀ b₀ κ₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧ 0 < κ₀ ∧
      ∀ (q : κ) (v : E) (H : ℝ) (hH : 0 < H) (T : E ≃L[ℝ] F) (w : F),
        (∀ z, m * ‖z‖ ≤ ‖T z‖) → (∀ z, ‖T z‖ ≤ M * ‖z‖) →
        let b := scaledTranslatedBasis (bases q) v H hH
        let K := convexHull ℝ (range (affineImageBasis b T w))
        K.Nonempty ∧ Bornology.IsBounded K ∧ a₀ * H ≤ Metric.diam K ∧
          Metric.diam K ≤ b₀ * H ∧ 0 < physicalInradius K ∧
          Metric.diam K / physicalInradius K ≤ κ₀ := by
  obtain ⟨D, hD, hdist⟩ := exists_finite_reference_vertex_distance_bound bases
  obtain ⟨r, hr, hRef⟩ := exists_finite_reference_inscribed_ball bases
  refine ⟨2 * m * r, 2 * M * D, (2 * M * D) / (m * r), by positivity,
    by positivity, by positivity, ?_⟩
  intro q v H hH T w hlower hupper
  let b := scaledTranslatedBasis (bases q) v H hH
  let S := convexHull ℝ (range b)
  let c := v + H • referenceCenter (bases q)
  let K := convexHull ℝ (range (affineImageBasis b T w))
  dsimp only
  obtain ⟨hc, hRefBall⟩ := hRef q v H hH
  obtain ⟨j⟩ := b.nonempty
  have hcontain : S ⊆ closedBall (b j) (D * H) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact (hdist q v H hH).2 x hx j
  have hSbounded : Bornology.IsBounded S := isBounded_closedBall.subset hcontain
  have hSdiam : Metric.diam S ≤ 2 * D * H := by
    have h := Metric.diam_mono hcontain isBounded_closedBall
    exact h.trans ((Metric.diam_closedBall (mul_nonneg hD.le hH.le)).trans_eq (by ring))
  have hK : K = affineLinear T w '' S := affineImageBasis_carrier b T w
  have hne : K.Nonempty := by
    rw [hK]
    exact ⟨affineLinear T w c, c, hc, rfl⟩
  have hbounded : Bornology.IsBounded K := by
    rw [hK]
    exact affineLinear_image_bounded T w hSbounded
  have hball : closedBall (affineLinear T w c) ((m * r) * H) ⊆ K := by
    have hball₀ := affineLinear_closedBall_subset_image T w hm hlower hRefBall
    have heq : m * (H * r) = (m * r) * H := by ring
    rw [heq] at hball₀
    simpa only [hK] using hball₀
  have hupperDiam : Metric.diam K ≤ (2 * M * D) * H := by
    rw [hK]
    calc
      _ ≤ M * Metric.diam S := affineLinear_image_diam_le T w hSbounded
        (M := ⟨M, hM.le⟩) hupper
      _ ≤ M * (2 * D * H) := mul_le_mul_of_nonneg_left hSdiam hM.le
      _ = _ := by ring
  have hlowerDiam : (2 * m * r) * H ≤ Metric.diam K := by
    have h := Metric.diam_mono hball hbounded
    rw [Metric.diam_closedBall_eq _ (mul_nonneg (mul_pos hm hr).le hH.le)] at h
    convert h using 1 <;> ring
  obtain ⟨hρ, hratio⟩ := physical_shape_ratio_of_closedBall hne hbounded hH
    (mul_pos hm hr) (by positivity : 0 < 2 * M * D) hupperDiam hball
  exact ⟨hne, hbounded, hlowerDiam, hupperDiam, hρ, hratio⟩

end
end RitzMain.Geometry
