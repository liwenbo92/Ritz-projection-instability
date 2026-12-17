import RitzMain.Realization.CompactC2ShortPaths

/-! Convert controlled variation along the short paths and a displacement
bound into a global Lipschitz estimate on the actual closed domain. -/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry

section Quantitative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

theorem ThreeSegmentPath.dist_image_le {S : Set E} {x y : E} {L : ℝ}
    (hPath : ThreeSegmentPath S x y L) (g : E → F) {C : ℝ≥0}
    (hSeg : ∀ u v, segment ℝ u v ⊆ S → dist (g u) (g v) ≤ (C : ℝ) * dist u v) :
    dist (g x) (g y) ≤ (C : ℝ) * L := by
  obtain ⟨u, v, h₁, h₂, h₃, hL⟩ := hPath
  calc
    dist (g x) (g y) ≤ dist (g x) (g u) + (dist (g u) (g v) + dist (g v) (g y)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ ≤ (C : ℝ) * dist x u + ((C : ℝ) * dist u v + (C : ℝ) * dist v y) :=
      add_le_add (hSeg x u h₁) (add_le_add (hSeg u v h₂) (hSeg v y h₃))
    _ = (C : ℝ) * (dist x u + dist u v + dist v y) := by ring
    _ ≤ (C : ℝ) * L := mul_le_mul_of_nonneg_left hL C.coe_nonneg

omit [NormedSpace ℝ E] in
/-- For far pairs the two displacement bounds suffice, including pairs on
different components. The near estimate is used only below the stated radius. -/
theorem lipschitzOnWith_of_near_dist_of_norm_bound {S : Set E} {g : E → F}
    {δ K B : ℝ≥0} (hδ : 0 < δ)
    (hNear : ∀ x ∈ S, ∀ y ∈ S, dist x y < (δ : ℝ) →
      dist (g x) (g y) ≤ (K : ℝ) * dist x y)
    (hSup : ∀ x ∈ S, ‖g x‖ ≤ (B : ℝ)) :
    LipschitzOnWith (max K (2 * B / δ)) g S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_cases hxy : dist x y < (δ : ℝ)
  · exact (hNear x hx y hy hxy).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K (2 * B / δ)) dist_nonneg)
  · have hfar : (δ : ℝ) ≤ dist x y := le_of_not_gt hxy
    have hδ' : 0 < (δ : ℝ) := hδ
    let C : ℝ≥0 := 2 * B / δ
    calc
      dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := by
        rw [dist_eq_norm]
        exact norm_sub_le _ _
      _ ≤ 2 * (B : ℝ) := by linarith [hSup x hx, hSup y hy]
      _ = (C : ℝ) * (δ : ℝ) := by
        simp only [C, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]
        rw [div_mul_cancel₀ _ hδ'.ne']
      _ ≤ (C : ℝ) * dist x y := mul_le_mul_of_nonneg_left hfar C.coe_nonneg
      _ ≤ (↑(max K C) : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K C) dist_nonneg

end Quantitative

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] {Ω : Set E}

/-- On the actual closed domain a scale-linear estimate along segments and a
scale-quadratic displacement bound imply one scale-linear global bound.
The constant precedes the scale and error map. -/
theorem HasOneSidedC2Boundary.exists_global_lipschitz_error_bound
    (hC2 : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω)
    (hcompact : IsCompact (closure Ω)) (L B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {H : ℝ≥0}, H ≤ 1 → ∀ g : E → F,
      (∀ x y, segment ℝ x y ⊆ closure Ω →
        dist (g x) (g y) ≤ (↑(L * H) : ℝ) * dist x y) →
      (∀ x ∈ closure Ω, ‖g x‖ ≤ (↑(B * H ^ 2) : ℝ)) →
      LipschitzOnWith (C * H) g (closure Ω) := by
  obtain ⟨δ, A, hδ, _, hPath⟩ := hC2.exists_uniform_threeSegmentPaths hΩ hcompact
  let C := max (L * A) (2 * B / δ)
  refine ⟨C, fun {H} hH g hSeg hSup => ?_⟩
  have hNear (x : E) (hx : x ∈ closure Ω) (y : E) (hy : y ∈ closure Ω)
      (hxy : dist x y < (δ : ℝ)) :
      dist (g x) (g y) ≤ (↑((L * H) * A) : ℝ) * dist x y := by
    simpa only [NNReal.coe_mul, mul_assoc] using (hPath x hx y hy hxy).dist_image_le g hSeg
  have hLip := lipschitzOnWith_of_near_dist_of_norm_bound hδ hNear hSup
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

end RitzMain.Geometry
