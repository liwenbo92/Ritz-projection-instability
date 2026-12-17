import RitzPk.CornerV5Penalty
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace RitzPk.CornerV5
variable {m : ℕ}
local notation "I" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+2))

open Weights

open MeasureTheory

def height (m : ℕ) : EuclideanSpace ℝ (Fin (m+2)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ∑ i, x i
    map_add' := by intros; simp [sum_add_distrib]
    map_smul' := by intros; simp [mul_sum] }

theorem height_chart (z : I → ℝ) (t : ℝ) :
    height m (chart m (z,t)) = ∑ i, z i := by
  change ∑ i, chart m (z,t) i = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ (n:=m)]
  simp [chart]
  ring

def trial (m : ℕ) := (16/5:ℝ) • height m

theorem trial_data (m : ℕ) (ε : ℝ) :
    trial m (top m) - 11/5 = 1 ∧ trial m (bot m) - 11/5 = -2 ∧
    ∀ i : Fin (m+1), trial m (mid ε i) - 11/5 = 0 := by
  have ht : height m (top m) = 1 := by
    unfold top
    rw [height_chart]
    simp
    field_simp
  simp only [trial,bot,mid,smul_apply,smul_eq_mul,map_smul,
    ht,height_chart,sum_ite_eq,mem_univ,if_true]
  norm_num

theorem trial_bound (m : ℕ) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    (∫ _x in thin m ε, ‖trial m‖^2) ≤ volume.real (thin m 1)*‖trial m‖^2 := by
  rw [setIntegral_const,smul_eq_mul,thin_volume m hε]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (volume_pos m).le he) (sq_nonneg _)

end RitzPk.CornerV5
