import RitzPk.Completion.Geometry.ExactClearanceHierarchy
import RitzPk.Completion.Core.BackgroundInsertionGeometry

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Common geometric input to full-depth interior insertion. The
level can skip arbitrarily far. Logarithmic control is needed only
when choosing the final graded family. -/
structure MovingGrid (Ω : TopologicalSpace.Opens (E d)) where
  dimension_pos : 0 < d
  bounded : Bornology.IsBounded (Ω : Set (E d))
  nonempty : (Ω : Set (E d)).Nonempty
  (a b shape : ℝ)
  a_pos : 0 < a
  b_pos : 0 < b
  shape_pos : 0 < shape
  level : ℕ → ℕ
  increasing : StrictMono level
  domain : ℕ → TopologicalSpace.Opens (E d)
  mesh : ∀ n, BoundaryFittedMesh (domain n)
  domain_nonempty : ∀ n, (domain n : Set (E d)).Nonempty
  inside : ∀ n, closure (domain n : Set (E d)) ⊆ (Ω : Set (E d))
  strictNested : ∀ n, closure (domain n : Set (E d)) ⊆ (domain (n+1) : Set (E d))
  exhausts : ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∀ᶠ n in atTop, K ⊆ (domain n : Set (E d))
  mesh_bounds : ∀ n,
    (∀ s : simplicialTopCells (mesh n).complex,
      a*dyadic (level n) ≤ diam (simplicialTopCellHull _ s) ∧
        diam (simplicialTopCellHull _ s) ≤ b*dyadic (level n)) ∧
      (mesh n).ShapeBound shape

namespace MovingGrid
variable (Q : MovingGrid Ω)

def scale (n : ℕ) : ℝ := dyadic (Q.level n)

theorem scale_pos (n : ℕ) : 0 < Q.scale n := dyadic_pos _

theorem scale_tends : Tendsto Q.scale atTop (𝓝 0) :=
  dyadic_tendsto_zero.comp Q.increasing.tendsto_atTop

include Q in
theorem frontier_nonempty : (frontier (Ω : Set (E d))).Nonempty :=
  bounded_open_frontier_nonempty Q.dimension_pos Ω Q.bounded Q.nonempty

theorem domain_bounded (n : ℕ) : Bornology.IsBounded (Q.domain n : Set (E d)) :=
  Q.bounded.subset (subset_closure.trans (Q.inside n))

theorem domain_frontier_nonempty (n : ℕ) : (frontier (Q.domain n : Set (E d))).Nonempty :=
  bounded_open_frontier_nonempty Q.dimension_pos _ (Q.domain_bounded n) (Q.domain_nonempty n)

theorem domain_mono : Monotone (fun n => (Q.domain n : Set (E d))) :=
  monotone_nat_of_le_succ (fun n => subset_closure.trans (Q.strictNested n))

theorem strict_of_lt {i j : ℕ} (h : i < j) :
    closure (Q.domain i : Set (E d)) ⊆ (Q.domain j : Set (E d)) :=
  (Q.strictNested i).trans (Q.domain_mono (Nat.succ_le_of_lt h))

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

end MovingGrid

namespace ExactClearanceHierarchy
variable (Q : ExactClearanceHierarchy Ω)

def moving : MovingGrid Ω where
  dimension_pos := Q.dimension_pos
  bounded := Q.bounded
  nonempty := Q.nonempty
  a := Q.a
  b := Q.b
  shape := Q.shape
  a_pos := Q.a_pos
  b_pos := Q.b_pos
  shape_pos := Q.shape_pos
  level := Q.level
  increasing := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h := Q.skip_pos
    simp only [level, linearLevel, Nat.mul_add, Nat.mul_one]
    omega
  domain := Q.domain
  mesh := Q.mesh
  domain_nonempty := Q.domain_nonempty
  inside := Q.inside
  strictNested := Q.strictNested
  exhausts := Q.exhausts
  mesh_bounds := Q.mesh_bounds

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
            physicalInradius (simplicialTopCellHull (Q.mesh n).complex s) :=
  Q.moving.fixed_hosts

end ExactClearanceHierarchy

end RitzPk.Completion.Geometry
