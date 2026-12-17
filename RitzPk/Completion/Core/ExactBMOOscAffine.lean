import RitzPk.Completion.Core.Domains
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant
import RitzMain.Geometry.EuclideanSimilarityEnergy
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.BMO.AffineOsc
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric Filter

variable {d : ℕ}

theorem ball_mass_pos (c : E d) {s : ℝ} (hs : 0 < s) :
    0 < volume.real (ball c s) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨c, mem_ball_self hs⟩).ne'
    isBounded_ball.measure_lt_top.ne

/-- Reuse the verified P1 scaling formula, including translations. -/
theorem ball_mass_from_origin (c : E d) (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (ball c (ρ*s)) = ρ^d * volume.real (ball (0 : E d) s) := by
  have hi : (fun x : E d => c + ρ • x) '' ball (0 : E d) s = ball c (ρ*s) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos hρ]
      exact mul_lt_mul_of_pos_left (by simpa only [mem_ball,dist_zero_right] using hz) hρ
    · intro hx
      have hx' : ‖x-c‖ < ρ*s := by simpa only [mem_ball,dist_eq_norm] using hx
      refine ⟨ρ⁻¹ • (x-c),?_,?_⟩
      · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hρ),← div_eq_inv_mul,div_lt_iff₀ hρ,mul_comm s]
        exact hx'
      · dsimp only
        rw [smul_inv_smul₀ hρ.ne']
        abel
  rw [← hi]
  exact RitzMain.Geometry.euclideanSimilarity_volume_real _ c ρ hρ

theorem ball_mass_scale (c : E d) (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (ball c (ρ*s)) = ρ^d * volume.real (ball c s) := by
  have hc : volume.real (ball c s) = volume.real (ball (0 : E d) s) := by
    simpa only [one_mul,one_pow] using ball_mass_from_origin c s zero_lt_one
  rw [ball_mass_from_origin c s hρ,hc]

def differential (e : E d ≃ᵃ[ℝ] E d) : E d →L[ℝ] E d :=
  e.linear.toContinuousLinearEquiv.toContinuousLinearMap

theorem has_derivative (e : E d ≃ᵃ[ℝ] E d) (x : E d) :
    HasFDerivAt e (differential e) x := by
  have he : (e : E d → E d) = fun y => e 0 + differential e y := by
    funext y
    have hd : differential e y = e y - e 0 := by
      simpa only [vsub_eq_sub,sub_zero] using! e.toAffineMap.linearMap_vsub y (0 : E d)
    rw [hd]
    abel
  rw [he]
  exact (differential e).hasFDerivAt.const_add (e 0)

def jac (e : E d ≃ᵃ[ℝ] E d) : ℝ := |(differential e).det|

theorem jac_pos (e : E d ≃ᵃ[ℝ] E d) : 0 < jac e := by
  change 0 < |LinearMap.det e.linear.toLinearMap|
  exact abs_pos.mpr (LinearEquiv.isUnit_det' e.linear).ne_zero

theorem integrable_image_iff (e : E d ≃ᵃ[ℝ] E d) {S : Set (E d)}
    (hS : MeasurableSet S) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E d → F) :
    IntegrableOn f (e '' S) volume ↔ IntegrableOn (fun x => f (e x)) S volume := by
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (f := e) (f' := fun _ => differential e) volume hS
    (fun x _ => (has_derivative e x).hasFDerivWithinAt) e.injective.injOn f
  exact hi.trans (integrable_smul_iff (μ := volume.restrict S) (jac_pos e).ne'
    (fun x => f (e x)))

theorem integral_image (e : E d ≃ᵃ[ℝ] E d) {S : Set (E d)}
    (hS : MeasurableSet S) (g : E d → ℝ) :
    (∫ y in e '' S, g y) = jac e * ∫ x in S, g (e x) := by
  calc
    _ = ∫ x in S, jac e • g (e x) :=
      integral_image_eq_integral_abs_det_fderiv_smul
        (f := e) (f' := fun _ => differential e) volume hS
        (fun x _ => (has_derivative e x).hasFDerivWithinAt) e.injective.injOn g
    _ = _ := by simp only [smul_eq_mul]; exact integral_const_mul _ _

end RitzPk.Completion.BMO.AffineOsc
