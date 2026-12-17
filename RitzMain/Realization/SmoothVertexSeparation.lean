import RitzMain.Realization.C2LevelRayData

/-! Coherent nodal displacement away from the actual clipping level. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Geometry.C2LevelRayData
open Set Metric
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {Ω : Set X} {hC2 : HasOneSidedC2Boundary Ω}

def vertexNudge (D : C2LevelRayData Ω hC2) (A δ H : ℝ) (x : X) : X := by
  classical
  exact if x ∈ thickening D.innerRadius (frontier Ω) ∧ |D.ρ x + A * H ^ 2| < δ * H
    then (4 * δ * H) • D.W x else 0

theorem vertexNudge_norm_le (D : C2LevelRayData Ω hC2) (A : ℝ) {δ H : ℝ}
    (hδ : 0 ≤ δ) (hH : 0 ≤ H) (x : X) :
    ‖D.vertexNudge A δ H x‖ ≤ (4 * δ * (D.WBound : ℝ)) * H := by
  classical
  unfold vertexNudge
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (4 * δ * H) * (D.WBound : ℝ) := mul_le_mul_of_nonneg_left (D.W_bound x) (by positivity)
      _ = _ := by ring
  · rw [norm_zero]
    positivity

theorem vertexNudge_nonzero_mem_thickening (D : C2LevelRayData Ω hC2) (A δ H : ℝ)
    {x : X} (hx : D.vertexNudge A δ H x ≠ 0) :
    x ∈ thickening D.innerRadius (frontier Ω) := by
  classical
  unfold vertexNudge at hx
  split_ifs at hx with h
  · exact h.1
  · exact (hx rfl).elim

theorem vertexNudge_separates_level (D : C2LevelRayData Ω hC2) (A : ℝ) {δ H : ℝ}
    (hδ : 0 < δ) (hH : 0 < H) (hT : 4 * δ * H ≤ D.timeRadius)
    {x : X} (hx : x ∈ thickening D.innerRadius (frontier Ω)) :
    δ * H ≤ |D.ρ (x + D.vertexNudge A δ H x) + A * H ^ 2| := by
  classical
  unfold vertexNudge
  split_ifs with h
  · let T := 4 * δ * H
    have hT₀ : 0 < T := by dsimp [T]; positivity
    have hDeriv (t : ℝ) (ht : t ∈ Icc (-D.timeRadius) D.timeRadius) :
        (1 / 2 : ℝ) ≤ fderiv ℝ D.ρ (levelRay D.W x t) (D.W x) :=
      D.ray_derivative_lower x hx t (abs_le.mpr ht)
    have hSlope := lower_slope_along_levelRay (D.ρ_smooth.differentiable (by norm_num))
      D.W x hDeriv (s := 0) (t := T) ⟨by linarith [D.time_pos], D.time_pos.le⟩
      ⟨by linarith [D.time_pos], hT⟩ hT₀.le
    simp only [levelRay, zero_smul, add_zero, sub_zero] at hSlope
    have hLower := (abs_lt.mp h.2).1
    apply le_trans _ (le_abs_self _)
    dsimp only [T] at hSlope
    linarith
  · rw [add_zero]
    exact le_of_not_gt (fun he => h ⟨hx, he⟩)

def patchedVertexHeight (D : C2LevelRayData Ω hC2) (A H : ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ thickening (3 * D.innerRadius / 4) (frontier Ω) then D.ρ x + A * H ^ 2
    else if x ∈ Ω then -1 else 1

theorem patchedVertexHeight_nudge_separated (D : C2LevelRayData Ω hC2)
    (hFront : (frontier Ω).Nonempty) (A : ℝ) {δ H : ℝ}
    (hδ : 0 < δ) (hH : 0 < H) (hT : 4 * δ * H ≤ D.timeRadius)
    (hMove : (4 * δ * (D.WBound : ℝ)) * H ≤ D.innerRadius / 4) (hδH : δ * H ≤ 1)
    (x : X) :
    δ * H ≤ |D.patchedVertexHeight A H (x + D.vertexNudge A δ H x)| := by
  classical
  let y := x + D.vertexNudge A δ H x
  change δ * H ≤ |D.patchedVertexHeight A H y|
  unfold patchedVertexHeight
  split_ifs with hy hmem
  · have hY : infDist y (frontier Ω) < 3 * D.innerRadius / 4 :=
      (mem_thickening_iff_infDist_lt hFront).mp hy
    have hxy : dist x y ≤ D.innerRadius / 4 := by
      rw [dist_comm x y, dist_eq_norm]
      dsimp only [y]
      rw [add_sub_cancel_left]
      exact (D.vertexNudge_norm_le A hδ.le hH.le x).trans hMove
    have hDiff := (lipschitz_infDist_pt (frontier Ω)).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hDiff
    have hx : x ∈ thickening D.innerRadius (frontier Ω) := by
      apply (mem_thickening_iff_infDist_lt hFront).mpr
      linarith [le_abs_self (infDist x (frontier Ω) - infDist y (frontier Ω))]
    exact D.vertexNudge_separates_level A hδ hH hT hx
  · simpa only [abs_neg, abs_one] using hδH
  · simpa only [abs_one] using hδH

end RitzMain.Geometry.C2LevelRayData
