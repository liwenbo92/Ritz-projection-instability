import RitzPk.Completion.Public.RegularFilteredComposition
import RitzPk.Completion.Public.PolynomialInverseRates

/-! Uniform smooth inversion on a compact set of normalized derivatives.
The inverse is taken in the finite-dimensional algebra of endomorphisms. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev Set Metric
open scoped Classical Topology

theorem inverse_ball (d n : ℕ) (L : ℝ) (_hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : E d →L[ℝ] E d, ‖e‖ ≤ L →
      (∀ v, ‖v‖ ≤ L * ‖e v‖) →
      JetBall n C (Ring.inverse : (E d →L[ℝ] E d) → (E d →L[ℝ] E d)) e := by
  let K := closedBall (0 : E d →L[ℝ] E d) L ∩
    ⋂ v : E d, {e : E d →L[ℝ] E d | ‖v‖ ≤ L * ‖e v‖}
  have hc : IsCompact K := by
    apply (isCompact_closedBall (0 : E d →L[ℝ] E d) L).inter_right
    apply isClosed_iInter
    intro v
    have hu : Continuous (fun e : E d →L[ℝ] E d => e v) :=
      continuous_id.clm_apply continuous_const
    exact isClosed_le continuous_const (continuous_const.mul hu.norm)
  have hr (e : E d →L[ℝ] E d) (he : e ∈ K) : ContDiffAt ℝ n Ring.inverse e := by
    have hi : Function.Injective e.toLinearMap := by
      intro x y h
      have h0 : e (x-y) = 0 := by rw [map_sub,show e x = e y from h,sub_self]
      have hv : ‖x-y‖ ≤ L * ‖e (x-y)‖ := mem_iInter.mp he.2 (x-y)
      rw [h0,norm_zero,mul_zero] at hv
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))
    let A : E d ≃L[ℝ] E d := (LinearEquiv.ofBijective e.toLinearMap
      ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
    let U : (E d →L[ℝ] E d)ˣ := ⟨e,A.symm.toContinuousLinearMap,
      by apply ContinuousLinearMap.ext; intro x; exact A.apply_symm_apply x,
      by apply ContinuousLinearMap.ext; intro x; exact A.symm_apply_apply x⟩
    exact contDiffAt_ringInverse ℝ U
  obtain ⟨C,hC,h⟩ := compact_ball n hc Ring.inverse hr
  refine ⟨C,hC,?_⟩
  intro e he hinv
  exact h e ⟨by simpa only [mem_closedBall,dist_zero_right] using he,mem_iInter.mpr hinv⟩

end RitzPk.Completion.Public.FilteredLift
