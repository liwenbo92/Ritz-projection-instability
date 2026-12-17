import RitzPk.Completion.Geometry.ConeChart
import RitzPk.Completion.Core.Domains

/-!
# Strict cones and one-sided graph charts

Use only the part of the height over the tangent ball. Membership is
transferred between points of the same chart using a strict inequality.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.ChartLimit
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric InnerProductSpace Filter
open scoped NNReal Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {z n x y : E d} {r : ℝ} {L : ℝ≥0}

/-- The oriented vector from y to x is strictly in the upper cone. -/
def Above (n : E d) (L : ℝ≥0) (x y : E d) : Prop :=
  (L:ℝ)*‖tangentPart n (x-y)‖ < inner ℝ n (x-y)

theorem above_open_axis : IsOpen {n : E d | Above n L x y} := by
  unfold Above tangentPart
  apply isOpen_lt <;> fun_prop

theorem above_open_first : IsOpen {x : E d | Above n L x y} := by
  unfold Above tangentPart
  apply isOpen_lt <;> fun_prop

theorem chart_lower {U : Set (E d)} {w : E d} (G : BoundaryGraph U w)
    (hG : LipschitzOnWith L G.height (ball 0 G.radius))
    (hx : x ∈ ball w G.radius) (hy : y ∈ ball w G.radius)
    (hin : x ∈ U) (hdiff : Above G.axis L x y) : y ∈ U := by
  have hf {a} (ha : a ∈ ball w G.radius) :
      tangentPart G.axis (a-w) ∈ ball 0 G.radius := by
    rw [mem_ball,dist_zero_right]
    exact (norm_tangentPart_le G.axis_unit _).trans_lt
      (by simpa only [mem_ball,dist_eq_norm] using ha)
  have hp := hG.dist_le_mul _ (hf hx) _ (hf hy)
  rw [Real.dist_eq,dist_eq_norm] at hp
  have hproj : tangentPart G.axis (x-w)-tangentPart G.axis (y-w) =
      tangentPart G.axis (x-y) := by
    have h := congrArg (fun v : tangentSubspace G.axis => (v:E d))
      (map_sub (tangentProjection G.axis G.axis_unit) (x-w) (y-w))
    simpa only [tangentProjection_coe,Submodule.coe_sub,sub_sub_sub_cancel_right] using h.symm
  rw [hproj] at hp
  have he : inner ℝ G.axis (x-w)-inner ℝ G.axis (y-w) = inner ℝ G.axis (x-y) := by
    rw [← inner_sub_right,sub_sub_sub_cancel_right]
  apply (G.mem_iff y hy).mpr
  unfold Above at hdiff
  linarith only [(G.mem_iff x hx).mp hin,he,(le_abs_self _).trans hp,hdiff]

/-- A single direction works on the whole smaller ball. -/
theorem graph_axis {U : Set (E d)} {w : E d} (hw : w ∈ ball z (r/2))
    (G : BoundaryGraph U w) (he : G.radius = r)
    (hG : LipschitzOnWith L G.height (ball 0 r)) :
    ∀ x ∈ ball z (r/2), ∀ y ∈ ball z (r/2), x ∈ U → Above G.axis L x y → y ∈ U := by
  have hs : ball z (r/2) ⊆ ball w G.radius := by
    rw [he]
    intro a ha
    rw [mem_ball] at *
    linarith [dist_triangle a z w,dist_comm z w]
  intro x hx y hy
  exact chart_lower G (by rwa [he]) (hs hx) (hs hy)

theorem nearby_boundary {U : Set (E d)} (hx : x ∈ U) (hz : z ∉ U)
    (h : dist x z < r) : ∃ w ∈ frontier U, w ∈ ball z r := by
  have hproper : Uᶜ ≠ univ := by
    intro he
    exact (show x ∈ Uᶜ by rw [he]; exact mem_univ _) hx
  obtain ⟨w,hw,he⟩ := exists_mem_frontier_infDist_compl_eq_dist
    (show z ∈ Uᶜ from hz) hproper
  rw [compl_compl] at he
  rw [frontier_compl] at hw
  refine ⟨w,hw,?_⟩
  rw [mem_ball,dist_comm,← he]
  exact (infDist_le_dist_of_mem hx).trans_lt (by rwa [dist_comm])

end RitzPk.ChartLimit
