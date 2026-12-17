import RitzMain.Realization.UniformPerturbedBoundaryCharts
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology

/-! Three physical segments stay in a closed one-sided graph domain.
Both endpoints are shifted in the inward axis direction, and the shifted
points are joined by their straight chord. -/

set_option autoImplicit false
noncomputable section
open Set Metric InnerProductSpace
open scoped NNReal

namespace RitzMain.Geometry

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polygonal path of at most three segments and bounded total length. -/
def ThreeSegmentPath (S : Set E) (x y : E) (L : ℝ) : Prop :=
  ∃ u v : E, segment ℝ x u ⊆ S ∧ segment ℝ u v ⊆ S ∧ segment ℝ v y ⊆ S ∧
    dist x u + dist u v + dist v y ≤ L

theorem ThreeSegmentPath.of_segment {S : Set E} {x y : E} {L : ℝ}
    (h : segment ℝ x y ⊆ S) (hL : dist x y ≤ L) : ThreeSegmentPath S x y L := by
  refine ⟨x, y, ?_, h, ?_, by simpa using hL⟩
  · rw [segment_same, singleton_subset_iff]
    exact h (left_mem_segment ℝ _ _)
  · rw [segment_same, singleton_subset_iff]
    exact h (right_mem_segment ℝ _ _)

theorem ThreeSegmentPath.joinedIn {S : Set E} {x y : E} {L : ℝ}
    (h : ThreeSegmentPath S x y L) : JoinedIn S x y := by
  obtain ⟨u, v, h₁, h₂, h₃, _⟩ := h
  exact (JoinedIn.of_segment_subset h₁).trans
    ((JoinedIn.of_segment_subset h₂).trans (JoinedIn.of_segment_subset h₃))

end Path

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Set E} {z : E}

theorem BoundaryGraph.mem_closure_iff_le (G : BoundaryGraph Ω z)
    (hΩ : IsOpen Ω) {M : ℝ≥0} (hG : LipschitzWith M G.height) {x : E}
    (hx : x ∈ ball z G.radius) :
    x ∈ closure Ω ↔ inner ℝ G.axis (x - z) ≤ G.height (tangentPart G.axis (x - z)) := by
  rw [closure_eq_self_union_frontier, mem_union, G.mem_iff x hx, G.frontier_iff_eq hΩ hG hx]
  exact le_iff_lt_or_eq.symm

/-- Nearby points in half of a chart have a path of length at most
`(3 + 2*M) * dist x y`, with all three segments in the actual closure. -/
theorem BoundaryGraph.threeSegmentPath_in_closure (G : BoundaryGraph Ω z)
    (hΩ : IsOpen Ω) {M : ℝ≥0} (hG : LipschitzWith M G.height)
    {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω)
    (hxB : x ∈ ball z (G.radius / 2)) (hyB : y ∈ ball z (G.radius / 2))
    (hclose : ((M : ℝ) + 1) * dist x y < G.radius / 2) :
    ThreeSegmentPath (closure Ω) x y ((3 + 2 * (M : ℝ)) * dist x y) := by
  let n := G.axis
  let hn : ‖n‖ = 1 := G.axis_unit
  let P := tangentProjection n hn
  let h (w : E) := G.height (tangentPart n (w - z))
  let c (w : E) := inner ℝ n (w - z)
  let a := ((M : ℝ) + 1) * dist x y
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hdistShift (w : E) (b : ℝ) (hb : 0 ≤ b) : dist (w - b • n) w = b := by
    rw [dist_eq_norm, show w - b • n - w = -(b • n) by abel, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hb, hn, mul_one]
  have hShiftBall (w : E) (hw : w ∈ ball z (G.radius / 2))
      (b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) : w - b • n ∈ ball z G.radius := by
    rw [mem_ball]
    have ht := dist_triangle (w - b • n) w z
    rw [hdistShift w b hb] at ht
    have hw' : dist w z < G.radius / 2 := hw
    change a < G.radius / 2 at hclose
    linarith
  have hShiftHeight (w : E) (b : ℝ) : h (w - b • n) = h w := by
    dsimp only [h]
    have heq : (w - b • n) - z = (w - z) - b • n := by abel
    rw [← tangentProjection_coe n hn, ← tangentProjection_coe n hn, heq,
      map_sub, map_smul, tangentProjection_axis, smul_zero, sub_zero]
  have hShiftLevel (w : E) (b : ℝ) : c (w - b • n) = c w - b := by
    dsimp only [c]
    have heq : (w - b • n) - z = (w - z) - b • n := by abel
    simp [heq, inner_sub_right, inner_smul_right, hn]
  have hOneSide (w : E) (hw : w ∈ closure Ω) (hwB : w ∈ ball z (G.radius / 2)) : c w ≤ h w :=
    (G.mem_closure_iff_le hΩ hG ((ball_subset_ball (half_le_self G.radius_pos.le)) hwB)).mp hw
  have hDown (w : E) (hw : w ∈ closure Ω) (hwB : w ∈ ball z (G.radius / 2)) :
      segment ℝ w (w - a • n) ⊆ closure Ω := by
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    have heq : w + t • (w - a • n - w) = w - (t * a) • n := by
      rw [show w - a • n - w = -(a • n) by abel, smul_neg, smul_smul, sub_eq_add_neg]
    change w + t • (w - a • n - w) ∈ closure Ω
    rw [heq]
    have hta : 0 ≤ t * a := mul_nonneg ht.1 ha
    have hta' : t * a ≤ a := mul_le_of_le_one_left ha ht.2
    apply (G.mem_closure_iff_le hΩ hG (hShiftBall w hwB (t * a) hta hta')).mpr
    change c (w - (t * a) • n) ≤ h (w - (t * a) • n)
    rw [hShiftLevel, hShiftHeight]
    exact (sub_le_self _ hta).trans (hOneSide w hw hwB)
  have hHeightLip (w v : E) : h w - h v ≤ (M : ℝ) * dist w v := by
    have hPdiff : ‖tangentPart n (w - z) - tangentPart n (v - z)‖ ≤ dist w v := by
      rw [← tangentProjection_coe n hn, ← tangentProjection_coe n hn, dist_eq_norm]
      change ‖P (w - z) - P (v - z)‖ ≤ ‖w - v‖
      rw [← map_sub, sub_sub_sub_cancel_right]
      exact tangentProjection_norm_le n hn (w - v)
    have hh := hG.norm_sub_le (tangentPart n (w - z)) (tangentPart n (v - z))
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left hPdiff M.coe_nonneg))
  have hLevelLip (w v : E) : c w - c v ≤ dist w v := by
    have heq : c w - c v = inner ℝ n (w - v) := by
      dsimp only [c]
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    rw [heq, dist_eq_norm]
    exact (le_abs_self _).trans (abs_normalCoord_le n hn (w - v))
  have hAcross : segment ℝ (x - a • n) (y - a • n) ⊆ closure Ω := by
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    let w := x + t • (y - x)
    have heq : x - a • n + t • (y - a • n - (x - a • n)) = w - a • n := by
      rw [sub_sub_sub_cancel_right]
      dsimp only [w]
      abel
    change x - a • n + t • (y - a • n - (x - a • n)) ∈ closure Ω
    rw [heq]
    have hwSeg : w ∈ segment ℝ x y := by
      rw [segment_eq_image']
      exact mem_image_of_mem _ ht
    have hwBall : w ∈ ball z (G.radius / 2) :=
      (convex_ball z _).segment_subset hxB hyB hwSeg
    have hdx : dist w x ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm, show w - x = t • (y - x) by simp [w],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev y x]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hpx : dist x w ≤ dist x y := by rwa [dist_comm x w]
    apply (G.mem_closure_iff_le hΩ hG (hShiftBall w hwBall a ha le_rfl)).mpr
    change c (w - a • n) ≤ h (w - a • n)
    rw [hShiftLevel, hShiftHeight]
    have hc := hLevelLip w x
    have hh := (hHeightLip x w).trans (mul_le_mul_of_nonneg_left hpx M.coe_nonneg)
    have hxside := hOneSide x hx hxB
    dsimp only [a]
    linarith
  refine ⟨x - a • n, y - a • n, hDown x hx hxB, hAcross, ?_, ?_⟩
  · rw [segment_symm]
    exact hDown y hy hyB
  · rw [dist_comm x (x - a • n), hdistShift x a ha, hdistShift y a ha]
    have hmid : dist (x - a • n) (y - a • n) = dist x y := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hmid]
    dsimp only [a]
    ring_nf
    exact le_rfl

end RitzMain.Geometry
