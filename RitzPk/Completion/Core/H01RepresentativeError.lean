import RitzMain.Realization.H01SmoothScalarComposition
import RitzMain.Analysis.H01Closure

/-!
# H01 graph error from actual value and gradient representatives

This is independent of polynomial degree and mesh geometry. The two
integrals are extended nonnegative integrals of actual representative
errors. Their relation to L2 norms is justified by integrable squares.
An infinite integral is never silently converted to a real zero.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev MeasureTheory Filter
open scoped ENNReal Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A small source-local bridge to the existing Mathlib L2 inner-product
identity.  Its import closure is independent of all public mesh families. -/
theorem L2_representative_square {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (v : Lp F 2 (volume : Measure (E d))) :
    ENNReal.ofReal (‖v‖^2) = ∫⁻ x, ENNReal.ofReal (‖v x‖^2) := by
  have hint : Integrable (fun x : E d => ‖v x‖^2) volume := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v v
  have he : ‖v‖^2 = ∫ x : E d, ‖v x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [he]
  exact ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall (fun x => sq_nonneg _))

theorem H01_error_le_representative_energy (φ : TestFunction Ω ℝ ⊤)
    (u : H01 Ω) (g : E d → ℝ)
    (hu : (H01_value Ω u : E d → ℝ) =ᵐ[volume] g)
    (hDu : (H01_gradient Ω u : E d → E d) =ᵐ[volume] gradient g) :
    ENNReal.ofReal (‖H01_test Ω φ-u‖^2) ≤
      (∫⁻ x, ENNReal.ofReal (‖g x-φ x‖^2)) +
        ∫⁻ x, ENNReal.ofReal (‖gradient g x-gradient (φ : E d → ℝ) x‖^2) := by
  let w := H01_test Ω φ-u
  have hnorm : ‖w‖^2 ≤ ‖H01_value Ω w‖^2+‖H01_gradient Ω w‖^2 := by
    change (max ‖H01_value Ω w‖ ‖H01_gradient Ω w‖)^2 ≤ _
    rcases le_total ‖H01_value Ω w‖ ‖H01_gradient Ω w‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hv : (∫⁻ x, ENNReal.ofReal (‖H01_value Ω w x‖^2)) =
      ∫⁻ x, ENNReal.ofReal (‖g x-φ x‖^2) := by
    apply lintegral_congr_ae
    filter_upwards [testPairLinear_value_ae Ω φ,hu,
      Lp.coeFn_sub (H01_value Ω (H01_test Ω φ)) (H01_value Ω u)]
      with x hx hux hsub
    change H01_value Ω (H01_test Ω φ) x = φ x at hx
    dsimp only [w]; rw [map_sub,hsub,Pi.sub_apply,hx,hux,norm_sub_rev]
  have hg : (∫⁻ x, ENNReal.ofReal (‖H01_gradient Ω w x‖^2)) =
      ∫⁻ x, ENNReal.ofReal (‖gradient g x-gradient (φ : E d → ℝ) x‖^2) := by
    apply lintegral_congr_ae
    filter_upwards [testPairLinear_gradient_ae Ω φ,hDu,
      Lp.coeFn_sub (H01_gradient Ω (H01_test Ω φ)) (H01_gradient Ω u)]
      with x hx hux hsub
    change H01_gradient Ω (H01_test Ω φ) x = gradient (φ : E d → ℝ) x at hx
    dsimp only [w]; rw [map_sub,hsub,Pi.sub_apply,hx,hux,norm_sub_rev]
  have h := ENNReal.ofReal_le_ofReal hnorm
  rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    L2_representative_square,L2_representative_square,hv,hg] at h
  exact h

end RitzPk.Completion
