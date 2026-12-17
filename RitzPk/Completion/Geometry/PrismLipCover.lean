import RitzPk.Completion.Geometry.PrismUniformResidual
import RitzMain.Realization.CappedFiniteSelectionLipschitz

set_option autoImplicit false
noncomputable section

namespace RitzPk.Completion.Geometry.Prism
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal

/-- One map on the union gives agreement on overlaps. Only scalar distance
functions are extended, so the Lipschitz constant does not grow. -/
theorem lipschitzOnWith_of_convex_closed_cover {X Y ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MetricSpace Y] [Finite ι]
    {S : Set X} (cells : ι → Set X) (g : X → Y) {K : ℝ≥0}
    (hS : Convex ℝ S) (hClosed : ∀ i, IsClosed (cells i))
    (hCover : S ⊆ ⋃ i, cells i) (hLip : ∀ i, LipschitzOnWith K g (cells i)) :
    LipschitzOnWith K g S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let f := fun z : X => dist (g z) (g y)
  have hpiece (i : ι) : LipschitzOnWith K f (cells i) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    exact (dist_dist_dist_le_left (g u) (g v) (g y)).trans
      ((hLip i).dist_le_mul u hu v hv)
  have hcont : ContinuousOn f S :=
    ((locallyFinite_of_finite cells).continuousOn_iUnion hClosed
      (fun i => (hpiece i).continuousOn)).mono hCover
  choose a ha heq using fun i => (hpiece i).extend_real
  have hs : LipschitzOnWith K f S := by
    apply Suspension.finiteScalarSelection_lipschitzOn_convex (a := a) hS hcont ha
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover hz)
    exact ⟨i, heq i hi⟩
  simpa only [f, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
    hs.dist_le_mul x hx y hy

variable {d : ℕ}

/-- Version of uniform_residual for covers carrying physical two-point
estimates. The constant precedes the scale, open set, covering and map. -/
theorem uniform_lip_cover (R : ℝ) (hR : 0 < R) (M L B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {H : ℝ≥0}, H ≤ 1 → ∀ {U : Set (E d)}, IsOpen U →
      HasUniformLipschitzBoundary U R M →
      ∀ {ι : Type*} [Finite ι] (cells : ι → Set (E d)) (g : E d → E d),
      (∀ i, IsClosed (cells i)) → (closure U ⊆ ⋃ i, cells i) →
      (∀ i, LipschitzOnWith (L * H) g (cells i)) →
      (∀ x ∈ closure U, ‖g x‖ ≤ (↑(B * H ^ 2) : ℝ)) →
      LipschitzOnWith (C * H) g (closure U) := by
  obtain ⟨δ, A, hδ, _, hPath⟩ := uniform_paths (d := d) R hR M
  let C := max (L * A) (2 * B / δ)
  refine ⟨C, ?_⟩
  intro H hH U hU hCharts ι inst cells g hClosed hCover hPieces hSup
  have hSeg (x y : E d) (hxy : segment ℝ x y ⊆ closure U) :
      dist (g x) (g y) ≤ (↑(L * H) : ℝ) * dist x y := by
    have hs := lipschitzOnWith_of_convex_closed_cover cells g
      (convex_segment (𝕜 := ℝ) x y) hClosed (hxy.trans hCover) hPieces
    exact hs.dist_le_mul x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)
  have hNear (x : E d) (hx : x ∈ closure U) (y : E d) (hy : y ∈ closure U)
      (hxy : dist x y < (δ : ℝ)) :
      dist (g x) (g y) ≤ (↑((L * H) * A) : ℝ) * dist x y := by
    simpa only [NNReal.coe_mul, mul_assoc] using
      (hPath hU hCharts x hx y hy hxy).dist_image_le g (C := L * H) hSeg
  have hLip := lipschitzOnWith_of_near_dist_of_norm_bound
    (K := (L * H) * A) (B := B * H ^ 2) hδ hNear hSup
  apply hLip.weaken
  apply max_le
  · calc
      (L * H) * A = (L * A) * H := by ring
      _ ≤ C * H := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hHH : H * H ≤ H := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (by positivity)
    calc
      2 * (B * H ^ 2) / δ = (2 * B / δ) * (H * H) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ (2 * B / δ) * H := mul_le_mul_of_nonneg_left hHH (by positivity)
      _ ≤ C * H := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end RitzPk.Completion.Geometry.Prism
