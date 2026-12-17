import RitzPk.FitV8Path
import RitzPk.FitV8Mixed

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public Set Filter MeasureTheory
open scoped NNReal Topology
variable {d k q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
    {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {R : FixedRealization Ω} {K : ℝ≥0} {G : PolynomialGeometryConstants}

theorem allLogs (U : StrongFamily B k hd .nonnegative C ell Λ ν) (p : ℝ) :
    Tendsto (fun j => ((U.stage j).output hd (U.source j)).toReal /
      (logScale ell (U.stage j).minimum)^p) atTop atTop := by
  apply tendsto_atTop_mono' atTop (Eventually.of_forall ?_) (U.allLogPowers |p| (abs_nonneg _))
  intro j
  have hl : 1 ≤ logScale ell (U.stage j).minimum := le_add_of_nonneg_right (abs_nonneg _)
  exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _)
    (Real.rpow_le_rpow_of_exponent_le hl (le_abs_self _))

theorem derivative_Lp (Z : Reading R q K G F) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun j => ∫ x in (Ω : Set (E d)), ‖fderiv ℝ (Z.motion.globalHomeomorphism j) x -
      ContinuousLinearMap.id ℝ (E d)‖ ^ p) atTop (𝓝 0) := by
  let S : Set (E d) := Ω
  let I := ContinuousLinearMap.id ℝ (E d)
  let A := fun (j : ℕ) x => fderiv ℝ (Z.motion.globalHomeomorphism j) x
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using (R.mesh.bounded.measure_lt_top (μ := volume))⟩
  have hm (j : ℕ) : AEStronglyMeasurable (fun x => ‖A j x - I‖ ^ p) (volume.restrict S) :=
    (((measurable_fderiv ℝ (Z.motion.globalHomeomorphism j)).sub
      (measurable_const (a := I))).norm.pow_const p).aestronglyMeasurable
  have hb (j : ℕ) : ∀ᵐ x ∂volume.restrict S, ‖‖A j x - I‖ ^ p‖ ≤ ((K : ℝ) + ‖I‖)^p := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    exact (norm_sub_le _ _).trans (add_le_add_left
      (norm_fderiv_le_of_lipschitz ℝ (Z.lip j) (x₀ := x)) _)
  have ht : ∀ᵐ x ∂volume.restrict S,
      Tendsto (fun j => ‖A j x - I‖ ^ p) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ae_restrict_of_ae Z.derivative,ae_restrict_mem Ω.isOpen.measurableSet] with x hx h
    have h₀ : Tendsto (fun j => A j x - I) atTop (𝓝 (I-I)) :=
      (hx h).sub tendsto_const_nhds
    simpa only [sub_self,norm_zero,Real.zero_rpow hp.ne'] using
      h₀.norm.rpow_const (Or.inr hp.le)
  simpa using tendsto_integral_of_dominated_convergence
    (fun _ : E d => ((K : ℝ) + ‖I‖)^p) hm (integrable_const _) hb ht

end RitzPk.FitV8
