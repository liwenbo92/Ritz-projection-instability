import RitzPk.V05Dilation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open RitzMain.Analysis.Poincare

theorem graph_estimate (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : TestFunction Ω ℝ ⊤) (M : ℝ), 0 ≤ M →
      (∀ x, ‖φ x‖ ≤ M) → (∀ x, ‖fderiv ℝ φ x‖ ≤ M) →
        ‖BaireInput.ofTest φ‖ ≤ A*M := by
  let μ := volume.restrict (Ω : Set (E d))
  let b := μ univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hb : b ≠ ⊤ := by
    unfold b μ
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hΩ.measure_lt_top.ne
  obtain ⟨K,hK,h⟩ := BaireInput.ofTest_norm_bound hd hΩ
  refine ⟨K * (1 + b.toReal),by positivity,fun φ M hM hv hdv => ?_⟩
  rw [mul_assoc]
  apply h _ _ (by positivity)
  · have hv' := eLpNorm_le_of_ae_bound (p:=∞) (μ:=μ) (Eventually.of_forall hv)
    simp only [ENNReal.toReal_top,inv_zero,ENNReal.rpow_zero,one_mul] at hv'
    exact hv'.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hM
      (le_add_of_nonneg_right ENNReal.toReal_nonneg)))
  · have ht : (H01_gradient Ω (H01_test Ω φ) : E d → E d) =ᵐ[volume] gradient φ :=
      testPairLinear_gradient_ae Ω φ
    rw [Lp.norm_def,eLpNorm_congr_ae ht,
      ← eLpNorm_restrict_eq_of_support_subset (f:=gradient φ) (test_gradient_support_subset Ω φ),
      eLpNorm_gradient_eq_fderiv]
    have hle := eLpNorm_le_of_ae_bound (p:=2) (μ:=μ) (Eventually.of_forall hdv)
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hb ENNReal.ofReal_ne_top) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM)

theorem graph_limit (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (f : TestFunction Ω ℝ ⊤) {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (h1 : ∀ i, s i ≤ 1)
    (hin : ∀ i, ∀ x ∈ (Ω : Set (E d)), s i • x ∈ (Ω : Set (E d)))
    (ht : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun i => BaireInput.ofTest (scaledTest f (hs i) (hin i))) atTop (𝓝 0) := by
  obtain ⟨A,ha,h⟩ := graph_estimate hd hΩ
  obtain ⟨C,hc,hb⟩ := two_bound f
  refine (tendsto_zero_iff_norm_tendsto_zero (f:=fun i => BaireInput.ofTest (scaledTest f (hs i) (hin i)))).mpr ?_
  apply squeeze_zero (fun _ => norm_nonneg _) (g:=fun i => A*(s i*C))
  · intro i
    apply h _ _ (mul_nonneg (hs i).le hc.le)
    · intro x
      change ‖dilate (s i) f x‖ ≤ _
      rw [← norm_iteratedFDeriv_zero (𝕜:=ℝ),dilate_norm f.contDiff (hs i) 0 (by decide)]
      exact mul_le_mul (by simpa [sq] using mul_le_of_le_one_right (hs i).le (h1 i))
        (hb 0 (by decide) _) (norm_nonneg _) (hs i).le
    · intro x
      change ‖fderiv ℝ (dilate (s i) f) x‖ ≤ _
      rw [← norm_iteratedFDeriv_one,dilate_norm f.contDiff (hs i) 1 (by decide)]
      simpa using mul_le_mul_of_nonneg_left (hb 1 (by decide) ((s i)⁻¹ • x)) (hs i).le
  · simpa using (ht.mul_const C).const_mul A

end RitzPk.CornerV5
