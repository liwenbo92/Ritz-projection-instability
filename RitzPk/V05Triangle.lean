import RitzPk.V05RieszBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {K : Set V}

variable {Ω : TopologicalSpace.Opens V} (M : BoundaryFittedMesh Ω)
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex

theorem triangle_interior (s : T) : (interior (cell s)).Nonempty := by
  have ha := M.complex.indep s.property.1
  have hn : Nonempty ↥s.val := Finset.Nonempty.to_subtype
    (Finset.card_pos.mp (by rw [s.property.2]; norm_num))
  unfold simplicialTopCellHull
  rw [(convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top,affineSpan_convexHull]
  have h := ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [E,s.property.2])
  simpa using h

theorem triangle_area_upper (s : T) :
    volume.real (cell s) ≤ diam (cell s)^2 * unitArea := by
  obtain ⟨x,hx⟩ := (triangle_interior M s).mono interior_subset
  have hs : cell s ⊆ closedBall x (diam (cell s)) :=
    fun _ hy => dist_le_diam_of_mem (simplicialTopCellHull_isBounded _ _) hy hx
  have h := measureReal_mono (μ:=volume) hs measure_closedBall_lt_top.ne
  rw [Measure.addHaar_real_closedBall _ _ diam_nonneg] at h
  simpa [E,unitArea] using h

theorem kernel_on_triangle {κ : ℝ} (hk : M.ShapeBound κ) (s : T)
    {z : V} (hz : z ∈ cell s) :
    ∃ (δ : P) (g : V → ℝ), tsupport g ⊆ cell s ∧ EqOn g δ (cell s) ∧
      (∀ p : P, (∫ x in cell s, g x * p x) = p z) ∧
      diam (cell s)^2 * (∫ x in cell s, (g x)^2) ≤ (2*κ)^2 * 64 / unitArea ∧
      (∫ x in cell s, |g x|) ≤ 64 := by
  have ht := simplicialTopCellHull_isCompact M.complex s
  obtain ⟨δ,hδ,h2,_,h1⟩ := affine_riesz_area ht (convex_convexHull _ _) (triangle_interior M s) hz
  let g := (cell s).indicator (δ : V → ℝ)
  have he : EqOn g δ (cell s) := fun _ h => indicator_of_mem h _
  refine ⟨δ,g,closure_minimal support_indicator_subset ht.isClosed,he,fun p => ?_,?_,?_⟩
  · exact (setIntegral_congr_fun ht.measurableSet
      (show EqOn (fun x => g x * p x) (fun x => δ x * p x) (cell s)
        from fun x hx => by dsimp only; rw [he hx])).trans (hδ p)
  · rw [setIntegral_congr_fun ht.measurableSet
      (show EqOn (fun x => g x ^2) (fun x => δ x ^2) (cell s)
        from fun x hx => by dsimp only; rw [he hx]),le_div_iff₀ area_unit_pos]
    have hs := area_shape ht ⟨z,hz⟩ (hk s).1 (hk s).2
    have hp : 0 ≤ ∫ x in cell s, (δ x)^2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    rw [mul_right_comm]
    apply (mul_le_mul_of_nonneg_right hs hp).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  exact (setIntegral_congr_fun ht.measurableSet
    (show EqOn (fun x => |g x|) (fun x => |δ x|) (cell s)
      from fun x hx => by dsimp only; rw [he hx])).trans_le h1

end RitzPk.PlanarV5
