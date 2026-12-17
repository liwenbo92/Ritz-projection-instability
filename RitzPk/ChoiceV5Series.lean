import RitzPk.ChoiceV5Count
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Group.FunctionSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RitzPk.AffineInterior.Selection
open Finset Filter
open scoped Classical Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def coef (a : Code) (j : ℕ) := ((a j).val+1 : ℝ) / (width j : ℝ)^2

theorem coef_pos (a : Code) (j : ℕ) : 0 < coef a j := by
  have := pos j
  unfold coef
  positivity

theorem coef_le (a : Code) (j : ℕ) : coef a j ≤ (width j : ℝ)⁻¹ := by
  have h : 0 < (width j : ℝ) := by exact_mod_cast pos j
  unfold coef
  field_simp
  exact_mod_cast (a j).isLt

theorem majorant : Summable (fun j => (width j : ℝ)⁻¹) := by
  apply summable_of_sum_range_le (c:=1) (fun _ => by positivity)
  intro n
  rw [sum_range (fun j => (width j : ℝ)⁻¹),fractions]
  exact sub_le_self _ (by positivity)

variable [CompleteSpace X] {x : ℕ → X} {B : ℝ}

omit [CompleteSpace X] in
theorem terms (hx : ∀ j, ‖x j‖ ≤ B) (a : Code) (j : ℕ) :
    ‖coef a j • x j‖ ≤ (width j : ℝ)⁻¹ * B := by
  rw [norm_smul,Real.norm_of_nonneg (coef_pos a j).le]
  exact mul_le_mul (coef_le a j) (hx j) (norm_nonneg _) (by positivity)

theorem converges (hx : ∀ j, ‖x j‖ ≤ B) (a : Code) :
    Summable (fun j => coef a j • x j) :=
  Summable.of_norm_bounded (majorant.mul_right B) (terms hx a)

def total (x : ℕ → X) (a : Code) := ∑' j, coef a j • x j

theorem continuous_total (hx : ∀ j, ‖x j‖ ≤ B) : Continuous (total x) := by
  apply continuous_tsum (f:=fun j a => coef a j • x j) _ (majorant.mul_right B)
    (fun j a => terms hx a j)
  intro j
  apply Continuous.smul _ continuous_const
  exact (continuous_of_discreteTopology (f:=fun i : Fin (width j) =>
    (i.val+1 : ℝ)/(width j : ℝ)^2)).comp (continuous_apply j)

end RitzPk.AffineInterior.Selection
