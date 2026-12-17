import RitzPk.Completion.Public.StagewiseLinks

/-! Compact smooth data suffice on both sides of the comparison.
Only original-domain inputs enter the ambient Ritz estimate. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialStagewise
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open Geometry.FaithfulLift
open scoped Topology Classical ENNReal NNReal Distributions

variable {d k : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {U : ℕ → TopologicalSpace.Opens (E d)} {M : ∀ i, MappedMesh (U i)}
  {R : MappedMesh Ω} {L : ℝ} (hB : Ω ≤ B) (hU : ∀ j, U j ≤ B)

/-- The test estimate and the uniform physical bi-Lipschitz budget
control the strong graph limit. Mere value displacement would not. -/
theorem push_limit (k : ℕ) (A : ∀ j, Link R (M j)) (hL : 0 < L)
    (hb : ∀ j, graphCost d (A j).L ≤ L)
    (test : ∀ φ : TestFunction Ω ℝ ⊤, Tendsto (fun j =>
      ‖H01_inclusion (hU j) (((A j).transport k).map (H01_test Ω φ)) -
        H01_inclusion hB (H01_test Ω φ)‖) atTop (𝓝 0))
    (u : H01 Ω) : Tendsto (fun j =>
      ‖H01_inclusion (hU j) (((A j).transport k).map u) - H01_inclusion hB u‖)
        atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε he
  have hp : 0 < L+1 := by positivity
  obtain ⟨φ,hφ⟩ := exists_H01_smooth_test_close Ω u (div_pos (half_pos he) hp)
  let v := H01_test Ω φ
  have hsmall : ‖u-v‖*(L+1) < ε/2 := (lt_div_iff₀ hp).mp hφ
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((test φ).eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N,?_⟩
  intro j hj
  let I := H01_inclusion hB
  let T := H01_inclusion (hU j)
  let P := ((A j).transport k).map
  have h₁ : ‖T (P u) - T (P v)‖ ≤ L * ‖u-v‖ := by
    rw [← map_sub,T.norm_map,← map_sub]
    exact ((A j).forwardBound k _).trans (mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _))
  have h₂ : ‖T (P v) - I v‖ < ε/2 := hN j hj
  have h₃ : ‖I v - I u‖ = ‖u-v‖ := by rw [norm_sub_rev,← map_sub,I.norm_map]
  have ht := dist_triangle (T (P u)) (T (P v)) (I u)
  have ht' := dist_triangle (T (P v)) (I v) (I u)
  simp only [dist_eq_norm] at ht ht'
  have hh : ‖T (P u) - I u‖ < ε := by linarith only [h₁,h₂,h₃,hsmall,ht,ht']
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using hh

theorem gradient_limit (hd : 2 ≤ d)
    (test : ∀ φ : TestFunction Ω ℝ ⊤, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, ∃ v : ((M j).pkStage k).V,
        ‖H01_inclusion hB (H01_test Ω φ)-H01_inclusion (hU j) v.val‖ < ε)
    (u : H01 Ω) : Tendsto (fun j => ‖H01_gradient B (H01_inclusion hB u -
      ((M j).pkStage k).ambientRitz B (hU j) hd (H01_inclusion hB u))‖)
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε he
  obtain ⟨φ,hφ⟩ := exists_H01_smooth_test_close Ω u (half_pos he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (test φ _ (half_pos he))
  refine ⟨N,?_⟩
  intro j hj
  obtain ⟨v,hv⟩ := hN j hj
  let w : extendedTrial (U j) B (hU j) ((M j).pkStage k).V :=
    ⟨H01_inclusion (hU j) v.val,v.val,v.property,rfl⟩
  let I := H01_inclusion hB
  have hclose : ‖I u - (w : H01 B)‖ < ε := by
    have ht := dist_triangle (I u) (I (H01_test Ω φ)) (w : H01 B)
    simp only [dist_eq_norm] at ht
    have h₁ : ‖I u - I (H01_test Ω φ)‖ < ε/2 := by rw [← map_sub,I.norm_map]; exact hφ
    have h₂ : ‖I (H01_test Ω φ) - (w : H01 B)‖ < ε/2 := hv
    exact ht.trans_lt (by linarith)
  letI : FiniteDimensional ℝ (show Submodule ℝ (H01 (U j)) from ((M j).pkStage k).V) := ((M j).pkStage k).finite
  have hb := innerFiniteTrialRitz_best_approximation (U j) B (hU j)
    ((M j).pkStage k).V hd ((M j).pkStage k).bounded (I u) w
  have h : ‖H01_gradient B (I u -
      ((M j).pkStage k).ambientRitz B (hU j) hd (I u))‖ < ε :=
    hb.trans_lt ((Geometry.gradient_le_graph_norm B _).trans_lt hclose)
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using h

end RitzPk.Completion.Public.PolynomialStagewise
