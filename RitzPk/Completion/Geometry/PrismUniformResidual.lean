import RitzPk.Completion.Geometry.SecantAmbient
import RitzMain.Realization.FiniteClosedPieceSegmentBound

set_option autoImplicit false
noncomputable section

namespace RitzPk.Completion.Geometry.Prism
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal

variable {d : ℕ}

theorem uniform_paths (R : ℝ) (hR : 0 < R) (M : ℝ≥0) :
    ∃ δ A : ℝ≥0, 0 < δ ∧ 1 ≤ A ∧
      ∀ {U : Set (E d)}, IsOpen U → HasUniformLipschitzBoundary U R M →
        ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y < (δ : ℝ) →
          ThreeSegmentPath (closure U) x y ((A : ℝ) * dist x y) := by
  let δ : ℝ≥0 := ⟨R / (4 * ((M : ℝ) + 1)), by positivity⟩
  let A : ℝ≥0 := 3 + 2 * M
  have hδ : 0 < δ := by
    change 0 < R / (4 * ((M : ℝ) + 1))
    positivity
  have hA : 1 ≤ A := by
    change (1 : ℝ) ≤ (A : ℝ)
    simp only [A, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    linarith [M.coe_nonneg]
  have hδle : (δ : ℝ) ≤ R / 4 :=
    div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith [M.coe_nonneg])
  refine ⟨δ, A, hδ, hA, ?_⟩
  intro U hU hCharts x hx y hy hxy
  have hshort : dist x y < R / 4 := hxy.trans_le hδle
  have hA' : (1 : ℝ) ≤ (A : ℝ) := hA
  have hlen : dist x y ≤ (A : ℝ) * dist x y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA' dist_nonneg
  by_cases hNear : ∃ z ∈ frontier U, dist x z < R / 4
  · obtain ⟨z, hz, hzx⟩ := hNear
    obtain ⟨I, hIr, hI⟩ := hCharts.2 z hz
    rw [← hIr] at hI
    obtain ⟨G, hGI, hGLip⟩ := SecantAmbient.extend_graph I hI
    have hGR := hGI.trans hIr
    have hxB : x ∈ ball z (G.radius / 2) := by
      rw [mem_ball, hGR]
      linarith
    have hyB : y ∈ ball z (G.radius / 2) := by
      rw [mem_ball, hGR]
      have ht := dist_triangle y x z
      rw [dist_comm y x] at ht
      linarith
    have hShift : ((M : ℝ) + 1) * dist x y < G.radius / 2 := by
      rw [hGR]
      change dist x y < R / (4 * ((M : ℝ) + 1)) at hxy
      have h := (lt_div_iff₀ (by positivity : 0 < 4 * ((M : ℝ) + 1))).mp hxy
      nlinarith
    have hpath := G.threeSegmentPath_in_closure hU hGLip hx hy hxB hyB hShift
    simpa only [A, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] using hpath
  · by_cases hAll : U = univ
    · apply ThreeSegmentPath.of_segment _ hlen
      simp [hAll]
    have hxU : x ∈ U := by
      rw [closure_eq_self_union_frontier, mem_union] at hx
      exact hx.resolve_right (fun h =>
        hNear ⟨x, h, by simpa only [dist_self] using (by linarith : 0 < R / 4)⟩)
    obtain ⟨z, hz, hDist⟩ := exists_mem_frontier_infDist_compl_eq_dist hxU hAll
    have hBall : ball x (R / 4) ⊆ U := by
      apply Set.Subset.trans (ball_subset_ball _) ball_infDist_compl_subset
      rw [hDist]
      exact le_of_not_gt (fun h => hNear ⟨z, hz, h⟩)
    have hxB : x ∈ ball x (R / 4) := mem_ball_self (by linarith)
    have hyB : y ∈ ball x (R / 4) := by rwa [mem_ball, dist_comm y x]
    exact ThreeSegmentPath.of_segment
      (((convex_ball x _).segment_subset hxB hyB).trans (hBall.trans subset_closure)) hlen

/-- The common constant is independent of the scale, occupied set and
number of pieces. Here g is the residual, e.g. the secant minus identity.
No separate continuity or finite segment-crossing premise is needed. -/
theorem uniform_residual (R : ℝ) (hR : 0 < R) (M L B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {H : ℝ≥0}, H ≤ 1 → ∀ {U : Set (E d)}, IsOpen U →
      HasUniformLipschitzBoundary U R M →
      ∀ {ι : Type*} [Finite ι] (cells : ι → Set (E d)) (g : E d → E d),
      (∀ i, IsClosed (cells i)) → (closure U ⊆ ⋃ i, cells i) →
      (∀ i x, x ∈ cells i → ∃ A : E d →L[ℝ] E d,
        HasFDerivWithinAt g A (cells i) x ∧ ‖A‖ ≤ (↑(L * H) : ℝ)) →
      (∀ x ∈ closure U, ‖g x‖ ≤ (↑(B * H ^ 2) : ℝ)) →
      LipschitzOnWith (C * H) g (closure U) := by
  obtain ⟨δ, A, hδ, _, hPath⟩ := uniform_paths (d := d) R hR M
  let C := max (L * A) (2 * B / δ)
  refine ⟨C, ?_⟩
  intro H hH U hU hCharts ι inst cells g hClosed hCover hD hSup
  have hPieces (i : ι) : ContinuousOn g (cells i) := by
    intro x hx
    obtain ⟨T, hT, _⟩ := hD i x hx
    exact hT.continuousWithinAt
  have hCont : ContinuousOn g (closure U) :=
    ((locallyFinite_of_finite cells).continuousOn_iUnion hClosed hPieces).mono hCover
  have hSeg (x y : E d) (hxy : segment ℝ x y ⊆ closure U) :
      dist (g x) (g y) ≤ (↑(L * H) : ℝ) * dist x y :=
    dist_image_le_of_closed_piece_derivatives_on_segment
      (K := L * H) cells g hClosed hCover hCont hD hxy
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
