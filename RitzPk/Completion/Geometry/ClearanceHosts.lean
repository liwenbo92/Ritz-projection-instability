import RitzPk.Completion.Geometry.ClearanceHierarchy
import RitzPk.Completion.Core.BackgroundInsertionGeometry

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace DyadicClearanceHierarchy
variable (Q : DyadicClearanceHierarchy Ω)

/-- The SAME closed ball is inside every late actual domain. Its radius,
the host onset and all shape/diameter constants are independent of depth. -/
theorem fixed_hosts :
    ∃ (x : E d) (r : ℝ) (start : ℕ), 0 < r ∧
      IsCompact (closedBall x r) ∧ closedBall x r ⊆ (Ω : Set (E d)) ∧
      ∀ n, start ≤ n →
        closedBall x r ⊆ (Q.domain n : Set (E d)) ∧
        ∃ s : simplicialTopCells (Q.mesh n).complex,
          simplicialTopCellHull (Q.mesh n).complex s ⊆ ball x r ∧
          Q.a*Q.scale n ≤ diam (simplicialTopCellHull (Q.mesh n).complex s) ∧
          diam (simplicialTopCellHull (Q.mesh n).complex s) ≤ Q.b*Q.scale n ∧
          (Q.a/Q.shape)*Q.scale n ≤
            physicalInradius (simplicialTopCellHull (Q.mesh n).complex s) := by
  obtain ⟨x, hx⟩ := Q.nonempty
  let r := infDist x (frontier (Ω : Set (E d)))/2
  have hr : 0 < r := half_pos (interior_clearance_pos Q.frontier_nonempty hx)
  have hKΩ : closedBall x r ⊆ (Ω : Set (E d)) := by
    apply (closedBall_subset_ball (half_lt_self
      (interior_clearance_pos Q.frontier_nonempty hx))).trans
    exact ball_subset_of_clearance Q.frontier_nonempty hx (le_refl _)
  have hcompact : IsCompact (closedBall x r) := isCompact_closedBall x r
  have hsize : ∀ᶠ n in atTop, Q.b*Q.scale n < r := by
    have ht : Tendsto (fun n => Q.b*Q.scale n) atTop (𝓝 0) := by
      simpa only [mul_zero] using Q.scale_tends.const_mul Q.b
    exact ht.eventually (Iio_mem_nhds hr)
  obtain ⟨start, hstart⟩ := eventually_atTop.mp
    ((Q.exhausts (closedBall x r) hcompact hKΩ).and hsize)
  refine ⟨x, r, start, hr, hcompact, hKΩ, ?_⟩
  intro n hn
  have hKD := (hstart n hn).1
  have hxD := hKD (mem_closedBall_self hr.le)
  obtain ⟨s, hxs⟩ := (Q.mesh n).exists_top_cell_of_closure (subset_closure hxD)
  have hdiam := (Q.mesh_bounds n).1 s
  have hshape := (Q.mesh_bounds n).2 s
  refine ⟨hKD, s, ?_, hdiam.1, hdiam.2, ?_⟩
  · intro y hy
    have hdist := dist_le_diam_of_mem
      (simplicialTopCellHull_isBounded (Q.mesh n).complex s) hy hxs
    exact (hdist.trans hdiam.2).trans_lt (hstart n hn).2
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ Q.shape_pos).mpr
    calc
      Q.a*Q.scale n ≤ diam (simplicialTopCellHull (Q.mesh n).complex s) := hdiam.1
      _ ≤ Q.shape*physicalInradius (simplicialTopCellHull (Q.mesh n).complex s) :=
        (div_le_iff₀ hshape.1).mp hshape.2
      _ = _ := mul_comm _ _

end DyadicClearanceHierarchy

end RitzPk.Completion.Geometry
