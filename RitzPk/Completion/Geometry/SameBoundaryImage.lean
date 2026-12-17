import RitzMain.Analysis.L2WeakGradient
import RitzMain.Realization.ConvexCellLevelClassification
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
variable {d : ℕ} {U : Set (E d)}

/-- A pointwise segment certificate, including both endpoints. Neither
the source nor the complement has to be connected. -/
theorem segment_in_image_of_eqOn_frontier (hU : IsOpen U) (e f : E d ≃ₜ E d)
    (he : ∀ x y, dist (e x - x) (e y - y) ≤ (1/2 : ℝ) * dist x y)
    (hf : ∀ x y, dist (f x - x) (f y - y) ≤ (1/2 : ℝ) * dist x y)
    (hag : EqOn e f (frontier U)) {x : E d} (hx : x ∈ U) :
    segment ℝ (e x) (f x) ⊆ f '' U := by
  have havoid : Disjoint (segment ℝ (e x) (f x)) (frontier (f '' U)) := by
    rw [← f.image_frontier]
    apply Set.disjoint_left.mpr
    rintro _ hseg ⟨z,hz,rfl⟩
    have hxz : 0 < dist x z := dist_pos.mpr (by
      rintro rfl
      rw [hU.frontier_eq] at hz
      exact hz.2 hx)
    let c := x + (f z - z)
    let r := (1/2 : ℝ) * dist x z
    have hdist (w : E d) : dist w c = dist (w-x) (f z-z) := by
      rw [dist_eq_norm,dist_eq_norm]
      dsimp only [c]
      congr 1
      abel
    have h₁ : e x ∈ closedBall c r := by
      rw [mem_closedBall,hdist,← hag hz]
      exact he x z
    have h₂ : f x ∈ closedBall c r := by
      rw [mem_closedBall,hdist]
      exact hf x z
    have hb := mem_closedBall.mp ((convex_closedBall c r).segment_subset h₁ h₂ hseg)
    have hfar : dist (f z) c = dist x z := by
      rw [dist_comm x z,dist_eq_norm,dist_eq_norm]
      dsimp only [c]
      congr 1
      abel
    rw [hfar] at hb
    dsimp only [r] at hb
    linarith
  rcases convex_subset_or_disjoint_closure_of_disjoint_frontier
      (convex_segment (𝕜 := ℝ) (e x) (f x)) (f.isOpenMap _ hU) havoid with h | h
  · exact h
  · exact (Set.disjoint_left.mp h (right_mem_segment ℝ _ _)
      (subset_closure (mem_image_of_mem f hx))).elim

/-- Two small ambient deformations agreeing on the frontier transport
the entire open set to the same open set. No global isotopy is needed. -/
theorem same_boundary_image (hU : IsOpen U) (e f : E d ≃ₜ E d)
    (he : ∀ x y, dist (e x - x) (e y - y) ≤ (1/2 : ℝ) * dist x y)
    (hf : ∀ x y, dist (f x - x) (f y - y) ≤ (1/2 : ℝ) * dist x y)
    (hag : EqOn e f (frontier U)) : e '' U = f '' U := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact segment_in_image_of_eqOn_frontier hU e f he hf hag hx (left_mem_segment ℝ _ _)
  · rintro _ ⟨x,hx,rfl⟩
    exact segment_in_image_of_eqOn_frontier hU f e hf he hag.symm hx (left_mem_segment ℝ _ _)

end RitzPk.Completion.Geometry
