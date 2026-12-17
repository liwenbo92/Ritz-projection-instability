import RitzMain.Realization.BoundaryGraphShortPaths

/-! Uniform short polygonal paths in the true closure. Compactness of the
boundary gives a common chart radius and slope. Away from the boundary a
whole interior ball is available. -/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E}

/-- The same radius and length multiplier work at every point of the closure.
No connectedness hypothesis is required. -/
theorem HasOneSidedC2Boundary.exists_uniform_threeSegmentPaths
    (hC2 : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω)
    (hcompact : IsCompact (closure Ω)) :
    ∃ (δ A : ℝ≥0), 0 < δ ∧ 1 ≤ A ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, dist x y < (δ : ℝ) →
        ThreeSegmentPath (closure Ω) x y ((A : ℝ) * dist x y) := by
  have hCompactF : IsCompact (frontier Ω) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨R, M, hR, hGraph⟩ := hC2.exists_uniform_lipschitz_boundaryGraphs hΩ hCompactF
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
  refine ⟨δ, A, hδ, hA, fun x hx y hy hxy => ?_⟩
  have hshort : dist x y < R / 4 := hxy.trans_le hδle
  have hA' : (1 : ℝ) ≤ (A : ℝ) := hA
  have hlen : dist x y ≤ (A : ℝ) * dist x y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA' dist_nonneg
  by_cases hNear : ∃ z ∈ frontier Ω, dist x z < R / 4
  · obtain ⟨z, hz, hzx⟩ := hNear
    obtain ⟨G, hGR, hGLip⟩ := hGraph z hz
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
    have hpath := G.threeSegmentPath_in_closure hΩ hGLip hx hy hxB hyB hShift
    simpa only [A, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] using hpath
  · by_cases hAll : Ω = univ
    · apply ThreeSegmentPath.of_segment _ hlen
      simp [hAll]
    have hxΩ : x ∈ Ω := by
      rw [closure_eq_self_union_frontier, mem_union] at hx
      exact hx.resolve_right (fun h => hNear ⟨x, h, by simpa only [dist_self] using (by linarith : 0 < R / 4)⟩)
    obtain ⟨z, hz, hDist⟩ := exists_mem_frontier_infDist_compl_eq_dist hxΩ hAll
    have hBall : ball x (R / 4) ⊆ Ω := by
      apply Set.Subset.trans (ball_subset_ball _) ball_infDist_compl_subset
      rw [hDist]
      exact le_of_not_gt (fun h => hNear ⟨z, hz, h⟩)
    have hxB : x ∈ ball x (R / 4) := mem_ball_self (by linarith)
    have hyB : y ∈ ball x (R / 4) := by rwa [mem_ball, dist_comm y x]
    exact ThreeSegmentPath.of_segment
      (((convex_ball x _).segment_subset hxB hyB).trans (hBall.trans subset_closure)) hlen

/-- Distinct path components of the actual closure have a common positive
separation radius. -/
theorem HasOneSidedC2Boundary.exists_path_component_separation
    (hC2 : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω)
    (hcompact : IsCompact (closure Ω)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ¬ JoinedIn (closure Ω) x y → (δ : ℝ) ≤ dist x y := by
  obtain ⟨δ, A, hδ, _, hPath⟩ := hC2.exists_uniform_threeSegmentPaths hΩ hcompact
  exact ⟨δ, hδ, fun x hx y hy hj => le_of_not_gt fun hxy => hj (hPath x hx y hy hxy).joinedIn⟩

end RitzMain.Geometry
