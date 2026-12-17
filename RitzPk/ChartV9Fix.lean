import RitzPk.ChartV9Regular
import RitzPk.Completion.Core.ShrinkingBallFlattening
import RitzPk.Completion.Public.FlowAffineStage
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.ChartsV09
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric ShrinkingBalls
open scoped NNReal

/-- Localize a small secant displacement without altering the image domain. -/
theorem fix_ball {d : ℕ} [NeZero d] {U : Set (E d)} {z : E d} {r : ℝ} (hr : 0 < r)
    (hU : ball z (2*r) ⊆ U) (X : E d ≃ₜ E d) (a b : ℝ)
    (hs : a + r⁻¹*b ≤ 1/2)
    (ha : ∀ x y, dist (X x-x) (X y-y) ≤ a*dist x y)
    (hb : ∀ x, dist (X x) x ≤ b) :
    ∃ Z : E d ≃ₜ E d, Z '' U = X '' U ∧ EqOn Z id (ball z r) ∧
      LipschitzWith (1 + 1/2 : ℝ≥0) Z ∧ LipschitzWith 2 Z.symm := by
  let w (x : E d) := 1 - cutoff z r x
  let f (x : E d) := w x • (X x-x)
  have hf : LipschitzWith (1/2 : ℝ≥0) f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hw : ‖w x‖ ≤ 1 := by
      unfold w
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cutoff_le_one _ _ _))]
      exact sub_le_self _ (cutoff_nonneg _ _ _)
    have hw' : ‖w x-w y‖ ≤ r⁻¹*dist x y := by
      rw [← dist_eq_norm]
      unfold w
      rw [dist_sub_left]
      simpa only [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)] using
        (cutoff_lipschitz z hr).dist_le_mul x y
    calc
      _ ≤ dist (f x) (w x • (X y-y)) + dist (w x • (X y-y)) (f y) := dist_triangle _ _ _
      _ = ‖w x‖ * dist (X x-x) (X y-y) + ‖w x-w y‖ * dist (X y) y := by
        unfold f
        simp only [dist_eq_norm, ← smul_sub, ← sub_smul, norm_smul]
      _ ≤ 1*(a*dist x y) + (r⁻¹*dist x y)*b := add_le_add
        (mul_le_mul hw (ha x y) dist_nonneg zero_le_one)
        (mul_le_mul hw' (hb y) dist_nonneg (by positivity))
      _ = (a + r⁻¹*b)*dist x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using hs) dist_nonneg
  obtain ⟨Z,hZ,hk,hj⟩ := Collar.exists_halfLipschitz_ambientHomeomorph hf
  refine ⟨Z,?_,?_,hk,hj⟩
  · have he : EqOn Z X Uᶜ := by
      intro x hx
      have hx' : 2*r ≤ dist x z := le_of_not_gt (fun h => hx (hU h))
      rw [hZ]
      unfold f w
      rw [cutoff_zero z hr hx',sub_zero,one_smul]
      abel
    have eq : Z '' Uᶜ = X '' Uᶜ := he.image_eq
    rw [Z.image_compl,X.image_compl] at eq
    exact compl_injective eq
  · intro x hx
    rw [hZ]
    unfold f w
    rw [cutoff_one z hr (ball_subset_closedBall hx),sub_self,zero_smul,add_zero]
    rfl

end RitzPk.Completion.Public.ChartsV09
