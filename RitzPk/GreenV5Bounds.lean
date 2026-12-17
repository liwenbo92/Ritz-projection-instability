import RitzPk.GreenV5Point
import RitzPk.LocalLog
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

open LocalEnergy Completion InnerProductSpace

variable (hΩ : Bornology.IsBounded (Ω : Set V))
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "a" => H01_dirichlet Ω

include hΩ in
theorem pairing_le (e w : H01 Ω) {B : ℝ}
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set V), ‖H01_gradient Ω w x‖ ≤ B) :
    |H01_dirichlet Ω e w| ≤ (∫ x in (Ω : Set V), ‖H01_gradient Ω e x‖) * B := by
  letI : IsFiniteMeasure (volume.restrict (Ω : Set V)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  have hi : IntegrableOn (fun x => ‖H01_gradient Ω e x‖) (Ω : Set V) volume :=
    ((Lp.memLp (H01_gradient Ω e)).restrict _).norm.integrable (by norm_num)
  rw [H01_dirichlet_eq_setIntegral,← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  filter_upwards [hb] with x hx
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

theorem kernel_le (s : T) (δ : P) (w : H01 Ω) {A : ℝ} (ha : 0 ≤ A)
    (h1 : (∫ x in cell s, |δ x|) ≤ 64)
    (hw : ∀ᵐ x ∂volume, |H01_value Ω w x| ≤ A) :
    |∫ x in cell s, δ x * H01_value Ω w x| ≤ 64*A := by
  have hi : IntegrableOn (fun x => |δ x|) (cell s) volume :=
    δ.continuous_of_finiteDimensional.abs.continuousOn.integrableOn_compact
      (simplicialTopCellHull_isCompact _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right h1 ha)
  rw [← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  filter_upwards [hw.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

end RitzPk.PlanarV5
