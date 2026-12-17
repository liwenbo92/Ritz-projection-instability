import RitzPk.Completion.Geometry.IntrinsicJacobianLimit
import RitzPk.Completion.Geometry.IntrinsicStokes
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The signed Jacobian integral of a compactly supported Lipschitz map

A coordinate edge has length h, so every discrete quotient is bounded
by the original Lipschitz constant. The first edge already forces the
whole product to vanish outside the support enlarged by one. Dominated
convergence now transfers exact finite-step cancellation to the actual
almost-everywhere derivative. No change of variables or local openness
is used here.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Intrinsic
open RitzMain.Analysis.Sobolev Set Metric Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal

variable {d : ℕ}

theorem jacComponents_continuous (G : E d → E d) (hG : Continuous G) (j : Fin d) :
    Continuous (jacComponents G j) :=
  (PiLp.continuous_apply 2 _ j).comp hG

theorem jacComponents_compact (G : E d → E d) (hc : HasCompactSupport G) (j : Fin d) :
    HasCompactSupport (jacComponents G j) := by
  change HasCompactSupport ((fun y : E d => y j) ∘ G)
  exact hc.comp_left (show (fun y : E d => y j) 0 = 0 from rfl)

theorem jac_unit_norm (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simpa only [EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i

theorem jac_step_bound (G : E d → E d) {L : ℝ≥0} (hG : LipschitzWith L G)
    {h : ℝ} (hp : 0 < h) (x : E d) (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    ‖stokesStep (jacComponents G) h x σ j‖ ≤ (L : ℝ) := by
  let p := stokesPrefix σ j
  let e : E d := EuclideanSpace.single (σ j) (1 : ℝ)
  let a := x + h • (p+e)
  let b := x + h • p
  have he : ‖e‖ = 1 := jac_unit_norm _
  have hab : dist a b = h := by
    unfold a b
    rw [dist_add_left,dist_eq_norm,← smul_sub,add_sub_cancel_left,norm_smul,he,
      mul_one,Real.norm_eq_abs,abs_of_pos hp]
  change ‖(G a j - G b j) / h‖ ≤ (L : ℝ)
  rw [norm_div,Real.norm_eq_abs h,abs_of_pos hp,div_le_iff₀ hp]
  calc
    ‖G a j - G b j‖ ≤ ‖G a - G b‖ := PiLp.norm_apply_le (G a-G b) j
    _ = dist (G a) (G b) := (dist_eq_norm _ _).symm
    _ ≤ _ := by simpa only [hab] using hG.dist_le_mul a b

def jacBound (d : ℕ) (L : ℝ≥0) : ℝ :=
  ∑ σ : Equiv.Perm (Fin d), ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ *
    ∏ _j : Fin d, (L : ℝ)

theorem jac_sum_bound (G : E d → E d) {L : ℝ≥0} (hG : LipschitzWith L G)
    (n : ℕ) (x : E d) : ‖jacSum G n x‖ ≤ jacBound d L := by
  unfold jacSum jacBound
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro σ _
  rw [norm_mul,norm_prod]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j _ => jac_step_bound G hG (jacStepSize_pos n) x σ j)) (norm_nonneg _)

/-- Only the first edge matters for the common support, independently
of the lengths of all the later prefixes. -/
theorem jac_sum_outside (hd : 0 < d) (G : E d → E d)
    {R : ℝ} (hR : ∀ y ∈ tsupport G, ‖y‖ ≤ R) (n : ℕ)
    (x : E d) (hx : x ∉ closedBall (0 : E d) (R+1)) : jacSum G n x = 0 := by
  have hx' : R+1 < ‖x‖ := by
    simpa only [mem_closedBall,dist_zero_right,not_le] using hx
  have hzero (y : E d) (hy : ‖x-y‖ ≤ 1) : G y = 0 := by
    by_contra h
    have hyR : ‖y‖ ≤ R := hR y (subset_closure (show y ∈ Function.support G from h))
    linarith [norm_sub_norm_le x y]
  let j : Fin d := ⟨0,hd⟩
  have hj (i : Fin d) : j ≤ i := Nat.zero_le i.val
  unfold jacSum
  apply Finset.sum_eq_zero
  intro σ _
  have hp : stokesPrefix σ j = 0 := Stokes.prefix_first σ hj
  apply mul_eq_zero.mpr
  right
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  have hshift : G (x + jacStepSize n • EuclideanSpace.single (σ j) (1 : ℝ)) = 0 := by
    apply hzero
    rw [norm_sub_rev,add_sub_cancel_left,norm_smul,jac_unit_norm,mul_one,Real.norm_eq_abs,
      abs_of_pos (jacStepSize_pos n)]
    exact jacStepSize_le n
  have hx0 : G x = 0 := hzero x (by simp)
  simp only [stokesStep,jacComponents,hp,zero_add,smul_zero,add_zero,hshift,hx0,
    sub_self,zero_div]

theorem jac_sum_continuous (G : E d → E d) (hG : Continuous G) (n : ℕ) :
    Continuous (jacSum G n) := by
  unfold jacSum
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro j _
  have ht (v : E d) : Continuous (fun x : E d => jacComponents G j (x+v)) :=
    (jacComponents_continuous G hG j).comp (continuous_id.add continuous_const)
  exact ((ht (jacStepSize n • (stokesPrefix σ j +
    EuclideanSpace.single (σ j) (1 : ℝ)))).sub
    (ht (jacStepSize n • stokesPrefix σ j))).div_const (jacStepSize n)

theorem jac_sum_integral_tendsto (hd : 0 < d) (G : E d → E d)
    {L : ℝ≥0} (hG : LipschitzWith L G) (hc : HasCompactSupport G) :
    Tendsto (fun n => ∫ x, jacSum G n x) atTop (𝓝 (∫ x, (fderiv ℝ G x).det)) := by
  obtain ⟨R,_,hR⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  let K := closedBall (0 : E d) (R+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  let B := K.indicator (fun _ : E d => jacBound d L)
  have hB : Integrable B volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine tendsto_integral_of_dominated_convergence B
    (fun n => (jac_sum_continuous G hG.continuous n).aestronglyMeasurable)
    hB ?_ (jac_sum_limit G hG)
  intro n
  refine Eventually.of_forall ?_
  intro x
  by_cases hx : x ∈ K
  · unfold B
    rw [indicator_of_mem hx]
    exact jac_sum_bound G hG n x
  · unfold B
    simp only [indicator_of_notMem hx,jac_sum_outside hd G hR n x hx,norm_zero,le_refl]

theorem integral_det_zero (hd : 2 ≤ d) (G : E d → E d) {L : ℝ≥0}
    (hG : LipschitzWith L G) (hc : HasCompactSupport G) :
    (∫ x, (fderiv ℝ G x).det) = 0 := by
  have hd' : 0 < d := by omega
  have hzero (n : ℕ) : (∫ x, jacSum G n x) = 0 :=
    integral_stokes_zero hd' (jacComponents G) (jacComponents_continuous G hG.continuous)
      (jacComponents_compact G hc) (jacStepSize n)
  have ht := jac_sum_integral_tendsto hd' G hG hc
  simp only [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end RitzPk.Completion.Geometry.Intrinsic
