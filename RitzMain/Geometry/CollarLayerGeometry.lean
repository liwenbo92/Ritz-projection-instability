import RitzMain.Geometry.ScalarPolytopeGeometry
import RitzMain.Geometry.HomotheticAnnulus

/-! Actual containments and disjoint interfaces for the three collar layers. -/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem self_subset_two_smul {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ P) :
    P ⊆ (2 : ℝ) • P := by
  intro x hx
  have hhalf : (1 / 2 : ℝ) • x ∈ P := by
    have h := hP h0 hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa only [smul_zero, zero_add] using h
  exact ⟨(1 / 2 : ℝ) • x, hhalf, by norm_num [smul_smul]⟩

theorem half_smul_subset_interior {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) : (1 / 2 : ℝ) • P ⊆ interior P := by
  rintro _ ⟨x, hx, rfl⟩
  have h := hP.combo_interior_self_mem_interior h0 hx (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [smul_zero, zero_add] using h

theorem two_smul_half_set (P : Set E) : (2 : ℝ) • ((1 / 2 : ℝ) • P) = P := by
  rw [smul_smul]
  norm_num

theorem two_smul_half_polytope_hull (V : Finset E) :
    (2 : ℝ) • convexHull ℝ (scaledPolytopeVertices (1 / 2 : ℝ) V : Set E) =
      convexHull ℝ (V : Set E) := by
  rw [convexHull_scaledPolytopeVertices, two_smul_half_set]

theorem two_smul_half_polytope_frontier (V : Finset E) :
    (2 : ℝ) • frontier (convexHull ℝ (scaledPolytopeVertices (1 / 2 : ℝ) V : Set E)) =
      frontier (convexHull ℝ (V : Set E)) := by
  rw [frontier_scaledPolytopeHull V _ (by norm_num), two_smul_half_set]

theorem frontier_subset_interior_two_smul {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) : frontier P ⊆ interior ((2 : ℝ) • P) := by
  intro x hx
  apply (mem_interior_scaled_body_iff_gauge_lt hP h0 (by norm_num : (0 : ℝ) < 2) x).mpr
  have h := gauge_smul_frontier hP h0 hx (by norm_num : (0 : ℝ) ≤ 1)
  simp only [one_smul] at h
  linarith

theorem disjoint_frontier_of_subset_interior {A P : Set E} (hAP : A ⊆ interior P) :
    Disjoint A (frontier P) := by
  apply Set.disjoint_left.mpr
  intro x hxA hxP
  exact hxP.2 (hAP hxA)

end RitzMain.Geometry.Collar
