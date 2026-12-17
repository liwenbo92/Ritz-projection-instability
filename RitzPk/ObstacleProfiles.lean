import RitzPk.ObstacleDensity
import RitzPk.ObstacleWindows

noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev MeasureTheory RitzPk.Completion
open scoped Classical Topology RealInnerProductSpace

variable {d : ℕ} {i j : Fin d} {α : ℝ}

structure Profile where
  h : ℝ → ℝ
  s : ℝ → ℝ
  deriv : ∀ x : ℝ, HasDerivAt h (s x) x
  cont : Continuous s
  zero : h 0 = 0
  small : ∀ x : ℝ, |x| ≤ 2 → -(1/4) ≤ h x
  growth : ∀ x R : ℝ, 1 ≤ R → |x| ≤ R →
    h x ≤ R^2 ∧ x*s x-h x ≤ R^2

theorem Profile.smooth (P : Profile) : ContDiff ℝ 1 P.h := by
  rw [contDiff_one_iff_deriv,show _root_.deriv P.h = P.s from funext fun x => (P.deriv x).deriv]
  exact ⟨fun x => (P.deriv x).differentiableAt,P.cont⟩

namespace Sparse

def primitive (x : ℝ) := ∫ t in (0:ℝ)..x, g t

theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_g.intervalIntegrable _ _)
    (continuous_g.stronglyMeasurableAtFilter _ _) continuous_g.continuousAt

theorem primitive_bound (x : ℝ) : |primitive x| ≤ |x|/8 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=x)
    (f:=g) (C:=1/8) (fun t _ => by rw [Real.norm_eq_abs]; exact g_bound t)
  rw [Real.norm_eq_abs,sub_zero] at h
  unfold primitive
  linarith

def profile : Profile where
  h := primitive
  s := g
  deriv := primitive_deriv
  cont := continuous_g
  zero := by simp [primitive]
  small := by intro x h;linarith [abs_le.mp (primitive_bound x)]
  growth := by
    intro x R hR hx
    have h := primitive_bound x
    have hs := mul_le_mul_of_nonneg_left (g_bound x) (abs_nonneg x)
    rw [←abs_mul] at hs
    constructor <;> nlinarith [abs_le.mp h, le_abs_self (x*g x)]

end Sparse
end RitzPk.Obstacle
