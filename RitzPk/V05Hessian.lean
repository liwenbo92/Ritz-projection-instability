import RitzPk.V05Dilation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def UnitHessian (f : E d → ℝ) : Prop :=
  (∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ 1) ∧ ∃ x, ‖iteratedFDeriv ℝ 2 f x‖ = 1

theorem normalize (f : TestFunction Ω ℝ ⊤) (ho : (0 : E d) ∉ (Ω : Set (E d)))
    (hne : ∃ x, f x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ UnitHessian (c • (f : E d → ℝ)) := by
  have ha (k : ℕ) : (↑k : ℕ∞ω) ≤ ↑(⊤ : ℕ∞) := mod_cast le_top
  obtain ⟨x,hx⟩ := hne
  have h0 : (0 : E d) ∉ tsupport f := fun h => ho (f.tsupport_subset h)
  obtain ⟨z,_,hz⟩ := f.hasCompactSupport.exists_isMaxOn
    ⟨x,subset_tsupport _ hx⟩
    (f.contDiff.continuous_iteratedFDeriv (m:=2) (ha 2)).norm.continuousOn
  let B := ‖iteratedFDeriv ℝ 2 f z‖
  have hb (y) : ‖iteratedFDeriv ℝ 2 f y‖ ≤ B := by
    by_cases hy : y ∈ tsupport f
    · exact hz hy
    have hs : iteratedFDeriv ℝ 2 f y = 0 := by
      by_contra h
      exact hy (support_iteratedFDeriv_subset 2 h)
    rw [hs,norm_zero]
    exact norm_nonneg _
  have hp : 0 < B := by
    by_contra! h
    have he (y) : fderiv ℝ (fderiv ℝ f) y = 0 := by
      have hle := (hb y).trans h
      rw [show 2 = 1 + 1 by rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at hle
      exact norm_le_zero_iff.mp hle
    have hd : Differentiable ℝ (fderiv ℝ f) :=
      (f.contDiff.fderiv_right (m:=1) (by simpa only [Nat.cast_add,Nat.cast_one] using ha (1+1))).differentiable one_ne_zero
    have he' (y) : fderiv ℝ f y = 0 :=
      (is_const_of_fderiv_eq_zero hd he y 0).trans (fderiv_of_notMem_tsupport ℝ h0)
    apply hx
    rw [is_const_of_fderiv_eq_zero (f.contDiff.differentiable (by simp)) he' x 0]
    exact notMem_tsupport_iff_eventuallyEq.mp h0 |>.eq_of_nhds
  have he (y) : ‖iteratedFDeriv ℝ 2 (B⁻¹ • (f : E d → ℝ)) y‖ =
      B⁻¹ * ‖iteratedFDeriv ℝ 2 f y‖ := by
    rw [iteratedFDeriv_const_smul_apply (f.contDiff.contDiffAt.of_le (ha 2)),
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  refine ⟨B⁻¹,inv_pos.mpr hp,fun y => ?_,z,?_⟩
  · rw [he,inv_mul_le_iff₀ hp,mul_one]
    exact hb y
  rw [he]
  exact inv_mul_cancel₀ hp.ne'

theorem scaled_hessian (f : TestFunction Ω ℝ ⊤) (hf : UnitHessian f)
    {s : ℝ} (hs : 0 < s) : UnitHessian (dilate s f) := by
  obtain ⟨x,hx⟩ := hf.2
  refine ⟨fun y => ?_,s • x,?_⟩
  · simpa [dilate_norm f.contDiff hs 2 le_rfl] using hf.1 (s⁻¹ • y)
  simp [dilate_norm f.contDiff hs 2 le_rfl,inv_smul_smul₀ hs.ne',hx]

end RitzPk.CornerV5
