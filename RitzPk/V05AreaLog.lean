import RitzPk.V05Triangle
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

def areaConstant (c α : ℝ) := 2 + |Real.log c| + |Real.log unitArea| + |α|

theorem area_log {c α : ℝ} (hc : 0 < c)
    (hne : (Ω : Set V).Nonempty) (harea : ∀ s : T, c*M.maxDiameter^α ≤ volume.real (cell s)) :
    1 + |Real.log M.minDiameter| ≤
      areaConstant c α * (1+|Real.log M.maxDiameter|) := by
  obtain ⟨s,hs⟩ := (M.minDiameter_isLeast hne).1
  change diam (cell s) = M.minDiameter at hs
  have ho : M.minDiameter ≤ M.maxDiameter := (M.maxDiameter_isGreatest hne).2
    (M.minDiameter_isLeast hne).1
  have hn : 0 < M.minDiameter := by
    have ht := (area_pos (simplicialTopCellHull_isCompact _ _) (triangle_interior M s)).trans_le
      (triangle_area_upper M s)
    rw [← hs]
    exact lt_of_le_of_ne diam_nonneg (by intro h; rw [← h] at ht; norm_num at ht)
  have hp := hn.trans_le ho
  have he := (harea s).trans (triangle_area_upper M s)
  rw [hs] at he
  have hl := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos hp _)) he
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hp α).ne',Real.log_rpow hp,
    Real.log_mul (pow_pos hn _).ne' area_unit_pos.ne',Real.log_pow] at hl
  push_cast at hl
  have h₁ := Real.log_le_log hn ho
  have h₂ := neg_le_abs (α*Real.log M.maxDiameter)
  rw [abs_mul] at h₂
  have h₃ : 1 + |Real.log M.minDiameter| ≤ 1 + |Real.log M.maxDiameter| +
      |Real.log c| + |Real.log unitArea| + |α| * |Real.log M.maxDiameter| := by
    have h₄ := mul_nonneg (abs_nonneg α) (abs_nonneg (Real.log M.maxDiameter))
    rcases le_total 0 (Real.log M.minDiameter) with h|h
    · rw [abs_of_nonneg h]
      linarith [le_abs_self (Real.log M.maxDiameter),abs_nonneg (Real.log c),
        abs_nonneg (Real.log unitArea)]
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (Real.log c),le_abs_self (Real.log unitArea),
      abs_nonneg (Real.log M.maxDiameter),abs_nonneg (Real.log c),abs_nonneg (Real.log unitArea)]
  apply h₃.trans
  unfold areaConstant
  linarith [abs_nonneg α, abs_nonneg (Real.log M.maxDiameter),
    mul_nonneg (abs_nonneg (Real.log c)) (abs_nonneg (Real.log M.maxDiameter)),
    mul_nonneg (abs_nonneg (Real.log unitArea)) (abs_nonneg (Real.log M.maxDiameter))]

end RitzPk.PlanarV5
