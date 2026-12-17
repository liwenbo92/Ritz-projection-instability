import RitzPk.ObstacleProfiles

/-! A bounded domain preserving the exact graph in the closed unit ball.
A cubic positive part closes the patch and has Lipschitz first derivative
on compact intervals. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev MeasureTheory RitzPk.Completion
open scoped Classical Topology RealInnerProductSpace

variable {d : ℕ} {i j : Fin d} {α : ℝ}

def hinge (t : ℝ) := max t 0 ^ 3

theorem hinge_deriv (t : ℝ) : HasDerivAt hinge (3*(max t 0)^2) t := by
  have he : hinge = fun x : ℝ => (|x|^(3:ℝ) + x^3)/2 := by
    funext x
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    unfold hinge
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h];ring
    rw [max_eq_left h,abs_of_nonneg h];ring
  rw [he]
  have h := ((hasDerivAt_abs_rpow t (by norm_num : (1:ℝ)<3)).add
    ((hasDerivAt_id' t).pow 3)).div_const 2
  convert! h using 1
  norm_num
  rcases le_total t 0 with ht|ht
  · rw [max_eq_right ht,abs_of_nonpos ht];ring
  rw [max_eq_left ht,abs_of_nonneg ht];ring

theorem hinge_smooth : ContDiff ℝ 1 hinge := by
  rw [contDiff_one_iff_deriv,show deriv hinge = fun t => 3*(max t 0)^2 from
    funext fun x => (hinge_deriv x).deriv]
  exact ⟨fun x => (hinge_deriv x).differentiableAt,by fun_prop⟩

namespace Profile
variable (P : Profile) (i j : Fin d)

def level (x : E d) := x j - P.h (x i) + hinge (‖x‖^2-1)

theorem level_smooth : ContDiff ℝ 1 (P.level i j) :=
  ((EuclideanSpace.proj (𝕜:=ℝ) j).contDiff.sub
    (P.smooth.comp (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff)).add
      (hinge_smooth.comp ((contDiff_norm_sq ℝ).sub contDiff_const))

theorem differential (x v : E d) :
    inner ℝ (gradient (P.level i j) x) v =
      v j - P.s (x i)*v i + 6*(max (‖x‖^2-1) 0)^2*inner ℝ x v := by
  have h₁ : HasFDerivAt (fun y : E d => y j) (EuclideanSpace.proj (𝕜:=ℝ) j) x :=
    (EuclideanSpace.proj (𝕜:=ℝ) j).hasFDerivAt
  have h₂ : HasFDerivAt (fun y : E d => y i) (EuclideanSpace.proj (𝕜:=ℝ) i) x :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt
  have h₃ := (P.deriv (x i)).comp_hasFDerivAt x h₂
  have h₄ := (hinge_deriv (‖x‖^2-1)).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1)
  rw [inner_gradient_left,show fderiv ℝ (P.level i j) x = _ from ((h₁.sub h₃).add h₄).fderiv]
  simp [innerSL_apply_apply]
  ring

def domain : TopologicalSpace.Opens (E d) :=
  ⟨{x | P.level i j x < 0},isOpen_lt (P.level_smooth i j).continuous continuous_const⟩

theorem bounded : Bornology.IsBounded (P.domain i j : Set (E d)) := by
  apply (isBounded_closedBall (x:=(0:E d)) (r:=3)).subset
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra! h
  have he := (P.growth (x i) ‖x‖ (by linarith) (coordinate_le x i)).1
  change P.level i j x < 0 at hx
  unfold level hinge at hx
  rw [max_eq_left (by nlinarith)] at hx
  have h1 : 8 ≤ ‖x‖^2-1 := by nlinarith
  have h2 : (‖x‖^2-1)*8 ≤ (‖x‖^2-1)^3 := by
    have hu := mul_le_mul_of_nonneg_left (show 8 ≤ (‖x‖^2-1)^2 by nlinarith)
      (show 0 ≤ ‖x‖^2-1 by linarith)
    linarith
  nlinarith [abs_le.mp (coordinate_le x j)]

end Profile
end RitzPk.Obstacle
