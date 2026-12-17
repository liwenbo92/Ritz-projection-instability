import RitzPk.CornerV5Fixed
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def dilate (s : ℝ) (f : E d → ℝ) : E d → ℝ := s^2 • (fun x => f (s⁻¹ • x))

theorem dilate_diff {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    ContDiff ℝ ∞ (dilate s f) :=
  (hf.comp (contDiff_id.const_smul s⁻¹)).const_smul (s^2)

theorem dilate_norm {f : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    {s : ℝ} (hs : 0 < s) (k : ℕ) (hk : k ≤ 2) (x : E d) :
    ‖iteratedFDeriv ℝ k (dilate s f) x‖ =
      s^(2-k) * ‖iteratedFDeriv ℝ k f (s⁻¹ • x)‖ := by
  have h : ContDiff ℝ (↑k) f := hf.of_le (mod_cast le_top)
  have hh : ContDiff ℝ (↑k) (fun x => f (s⁻¹ • x)) := h.comp (contDiff_id.const_smul _)
  unfold dilate
  rw [iteratedFDeriv_const_smul_apply hh.contDiffAt,iteratedFDeriv_comp_const_smul _ h,
    norm_smul,norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _),← mul_assoc,
    inv_pow,← pow_sub₀ _ hs.ne' hk]

def scaledTest (f : TestFunction Ω ℝ ⊤) {s : ℝ} (hs : 0 < s)
    (hin : ∀ x ∈ (Ω : Set (E d)), s • x ∈ (Ω : Set (E d))) :
    TestFunction Ω ℝ ⊤ where
  toFun := dilate s f
  contDiff' := dilate_diff f.contDiff _
  hasCompactSupport' :=
    (f.hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))).smul_left (f:=fun _ => s^2)
  tsupport_subset' := by
    let e : E d ≃ₜ E d := Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')
    have h : tsupport (dilate s f) ⊆ tsupport (f ∘ e) := by
      apply closure_mono
      intro x hx
      change s^2 * f (s⁻¹ • x) ≠ 0 at hx
      exact right_ne_zero_of_mul hx
    rw [tsupport_comp_eq_preimage] at h
    intro x hx
    have ht := hin (s⁻¹ • x) (f.tsupport_subset (h hx))
    rwa [smul_inv_smul₀ hs.ne'] at ht

theorem two_bound (f : TestFunction Ω ℝ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have h (k : ℕ) := (f.hasCompactSupport.iteratedFDeriv (𝕜:=ℝ) k).exists_bound_of_continuous
    (f.contDiff.continuous_iteratedFDeriv (mod_cast le_top))
  choose b hb using h
  refine ⟨1+|b 0|+|b 1|+|b 2|,by positivity,fun k hk x => (hb k x).trans ?_⟩
  interval_cases k <;> linarith [le_abs_self (b 0), le_abs_self (b 1), le_abs_self (b 2),
    abs_nonneg (b 0),abs_nonneg (b 1),abs_nonneg (b 2)]

end RitzPk.CornerV5
