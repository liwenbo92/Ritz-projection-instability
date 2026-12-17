import RitzPk.ObstacleRegular

/-! The derivative modulus of the global defining function is inherited
from the one-dimensional slope, up to a Lipschitz remainder. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev MeasureTheory RitzPk.Completion
open scoped Classical Topology RealInnerProductSpace

variable {d : ℕ} {i j : Fin d} {α : ℝ}

namespace Profile
variable (P : Profile) (i j : Fin d)

theorem gradient_eq (x : E d) :
    gradient (P.level i j) x =
      EuclideanSpace.single j 1 - EuclideanSpace.single i (P.s (x i)) +
        (6*(max (‖x‖^2-1) 0)^2) • x := by
  apply ext_inner_right ℝ
  intro v
  rw [P.differential]
  simp [inner_add_left,inner_sub_left,inner_smul_left,EuclideanSpace.inner_single_left]

theorem gradient_modulus {x y : E d} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖gradient (P.level i j) x - gradient (P.level i j) y‖ ≤
      |P.s (x i)-P.s (y i)| + 30*R^4*dist x y := by
  let a := max (‖x‖^2-1) 0
  let b := max (‖y‖^2-1) 0
  have hr := (norm_nonneg _).trans hx
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have ha' : a ≤ R^2 := max_le (by nlinarith [norm_nonneg x]) (sq_nonneg _)
  have hb' : b ≤ R^2 := max_le (by nlinarith [norm_nonneg y]) (sq_nonneg _)
  have he : |a-b| ≤ dist x y*(2*R) := by
    have h : |‖x‖^2 - ‖y‖^2| ≤ dist x y*(2*R) := by
      rw [sq_sub_sq,mul_comm (_+_),abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
      exact mul_le_mul (abs_norm_sub_norm_le _ _ |>.trans_eq (dist_eq_norm x y).symm)
        (by linarith) (by positivity) dist_nonneg
    apply le_trans _ h
    unfold a b
    rcases le_total (‖x‖^2-1) 0 with h1|h1 <;>
      rcases le_total (‖y‖^2-1) 0 with h2|h2 <;>
      simp only [max_eq_right h1,max_eq_left h1,max_eq_right h2,max_eq_left h2] <;>
      rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (‖x‖^2-‖y‖^2),neg_le_abs (‖x‖^2-‖y‖^2)]
  have hf : |a^2-b^2| ≤ dist x y*(2*R)*(2*R^2) := by
    rw [sq_sub_sq,mul_comm (_+_),abs_mul,abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul he (by linarith) (add_nonneg ha hb) (by positivity)
  have h1 : ‖(6*a^2) • (x-y)‖ ≤ 6*R^4 * dist x y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 6*a^2),dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ ha ha' 2]) (norm_nonneg _)
  have h2 : ‖(6*(a^2-b^2)) • y‖ ≤ 24*R^4 * dist x y := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 6))
      hy (norm_nonneg y) (by positivity)).trans_eq
    ring
  rw [P.gradient_eq i j x,P.gradient_eq i j y]
  let e := fun t : ℝ => (EuclideanSpace.single i t : E d)
  have heq : e (P.s (y i)) - e (P.s (x i)) = e (P.s (y i)-P.s (x i)) := by
    ext m
    by_cases hm : m=i <;> simp [e,hm]
  have he' : ‖e (P.s (y i)) - e (P.s (x i))‖ = |P.s (x i)-P.s (y i)| := by
    rw [heq,abs_sub_comm]; simp [e]
  have h3 := (norm_add_le (e (P.s (y i)) - e (P.s (x i)))
    ((6*a^2) • (x-y) + (6*(a^2-b^2)) • y)).trans
    (add_le_add he'.le ((norm_add_le _ _).trans (add_le_add h1 h2)))
  have h4 : 6*R^4 * dist x y + 24*R^4 * dist x y = 30*R^4 * dist x y := by ring
  rw [h4] at h3
  apply le_trans (le_of_eq ?_) h3
  congr 1
  unfold e a b
  rw [smul_sub,mul_sub,sub_smul]
  abel

end Profile
end RitzPk.Obstacle
