import RitzPk.ChoiceV5Series
import RitzPk.ChoiceV5Compact
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RitzPk.AffineInterior.Selection
open Finset Filter
open scoped Classical Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem spacing {a b : Code} {j : ℕ} (h : a j ≠ b j) :
    1 ≤ |coef a j - coef b j| * (width j : ℝ)^2 := by
  have hp : 0 < (width j : ℝ) := by exact_mod_cast pos j
  have h' : (a j).val ≠ (b j).val := fun e => h (Fin.ext e)
  unfold coef
  rw [← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hp),div_mul_cancel₀ _ (by positivity)]
  rcases lt_or_gt_of_ne h' with hl|hl
  · have hle : ((a j).val : ℝ)+1 ≤ (b j).val := by exact_mod_cast hl
    exact le_trans (by linarith) (neg_le_abs _)
  have hle : ((b j).val : ℝ)+1 ≤ (a j).val := by exact_mod_cast hl
  exact le_trans (by linarith) (le_abs_self _)

variable [CompleteSpace X]
theorem simultaneous (T : ℕ → X →L[ℝ] Y) (x : ℕ → X) {B : ℝ} (hx : ∀ j, ‖x j‖ ≤ B) :
    ∃ a : Code, ∀ j, ‖T j (x j)‖ ≤ 2*(width j : ℝ)^2 * ‖T j (total x a)‖ := by
  let good := fun j => {a : Code | ‖T j (x j)‖ ≤ 2*(width j : ℝ)^2 * ‖T j (total x a)‖}
  apply avoid good (fun j => isClosed_le continuous_const
    (continuous_const.mul (((T j).continuous.comp (continuous_total hx)).norm)))
  intro j a b ha hb he
  have h1 := lt_of_not_ge (show ¬ ‖T j (x j)‖ ≤ 2*(width j : ℝ)^2 * ‖T j (total x a)‖ from ha)
  have h2 := lt_of_not_ge (show ¬ ‖T j (x j)‖ ≤ 2*(width j : ℝ)^2 * ‖T j (total x b)‖ from hb)
  by_contra h
  have hne : a j ≠ b j := fun e => h (funext fun i => by
    by_cases hi : i = j
    · subst i; exact e
    exact he i hi)
  have ht : total x a - total x b = (coef a j - coef b j) • x j := by
    rw [total,total,← (converges hx a).tsum_sub (converges hx b),tsum_eq_single j,sub_smul]
    intro i hi
    simp [coef,he i hi]
  have hm := norm_sub_le (T j (total x a)) (T j (total x b))
  rw [← map_sub,ht,map_smul,norm_smul,Real.norm_eq_abs] at hm
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hm (sq_nonneg (width j : ℝ)),
    mul_le_mul_of_nonneg_right (spacing hne) (norm_nonneg (T j (x j)))]

end RitzPk.AffineInterior.Selection
