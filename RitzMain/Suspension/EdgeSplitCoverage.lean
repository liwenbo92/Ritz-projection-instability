import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic

/-!
Exact coverage for splitting one edge of a vertex hull. The segment split
is transported through the convex join with the remaining vertices.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.Suspension
open Set AffineMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem segment_eq_union_edge_split (a b : E) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    segment ℝ a b =
      segment ℝ a (lineMap a b t) ∪ segment ℝ (lineMap a b t) b := by
  apply Subset.antisymm
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨s, hs, rfl⟩
    by_cases h : s ≤ t
    · left
      rw [segment_eq_image_lineMap]
      refine ⟨s / t, ⟨div_nonneg hs.1 ht.le, (div_le_one ht).mpr h⟩, ?_⟩
      rw [lineMap_lineMap_right, div_mul_cancel₀ _ ht.ne']
    · right
      rw [segment_eq_image_lineMap]
      have hden : 0 < 1 - t := sub_pos.mpr ht'
      refine ⟨(s - t) / (1 - t),
        ⟨div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hden.le,
          (div_le_one hden).mpr (sub_le_sub_right hs.2 t)⟩, ?_⟩
      rw [lineMap_lineMap_left]
      congr 1
      calc
        1 - (1 - (s - t) / (1 - t)) * (1 - t) = t + (s - t) / (1 - t) * (1 - t) := by ring
        _ = s := by rw [div_mul_cancel₀ _ hden.ne']; ring
  · have hm : lineMap a b t ∈ segment ℝ a b := lineMap_mem_segment ℝ a b ⟨ht.le, ht'.le⟩
    exact union_subset
      ((convex_segment (𝕜 := ℝ) a b).segment_subset (left_mem_segment ℝ a b) hm)
      ((convex_segment (𝕜 := ℝ) a b).segment_subset hm (right_mem_segment ℝ a b))

/-- The remaining vertices may be empty. The statement uses the two literal
replacement vertex sets, and applies in any real module. -/
theorem convexHull_edge_split (a b : E) (S : Set E) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    convexHull ℝ (insert a (insert b S)) =
      convexHull ℝ (insert a (insert (lineMap a b t) S)) ∪
      convexHull ℝ (insert (lineMap a b t) (insert b S)) := by
  have hpair (x y : E) (T : Set E) : insert x (insert y T) = ({x, y} : Set E) ∪ T := by
    ext z
    simp [or_assoc]
  simp_rw [hpair]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa only [union_empty, convexHull_pair] using segment_eq_union_edge_split a b ht ht'
  · simp only [convexHull_union (insert_nonempty _ _) hS, convexHull_pair]
    rw [← convexJoin_union_left, ← segment_eq_union_edge_split a b ht ht']

end RitzMain.Geometry.Suspension
