import RitzMain.Realization.H01SmoothScalarComposition
import RitzMain.Realization.SimplicialRitzLpTop
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! A fixed-mesh lower bound transfers to a genuinely smooth unit input. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set Filter
open scoped Distributions ENNReal Topology

variable {d : ℕ}

theorem H01_ambient_bound_of_essentialSup_le (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm (H01_value Ω u) ∞ (volume.restrict (Ω : Set (E d))) ≤ ENNReal.ofReal M) :
    ∀ᵐ x ∂(volume : Measure (E d)), |H01_value Ω u x| ≤ M := by
  rw [← H01_value_eLpNorm_eq_restrict] at h
  have hn := enorm_ae_le_eLpNormEssSup (H01_value Ω u) (volume : Measure (E d))
  rw [← eLpNorm_exponent_top] at hn
  filter_upwards [hn] with x hx
  rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff hM, ofReal_norm]
  exact hx.trans h

theorem exists_unit_smooth_of_bounded_H01_output
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : TopologicalSpace.Opens (E d)) (T : H01 Ω →L[ℝ] Y) (u : H01 Ω)
    {M A : ℝ} (hM : 0 < M) (hA : 0 < A)
    (hu : eLpNorm (H01_value Ω u) ∞ (volume.restrict (Ω : Set (E d))) ≤ ENNReal.ofReal M)
    (hout : A ≤ ‖T u‖) :
    ∃ ψ : TestFunction Ω ℝ ⊤,
      eLpNorm (ψ : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) = 1 ∧
      A / (4 * M) ≤ ‖T (H01_test Ω ψ)‖ := by
  let μ : Measure (E d) := volume.restrict (Ω : Set (E d))
  obtain ⟨φs, hlim, hbound⟩ := exists_H01_bounded_test_sequence Ω u hM.le hM
    (H01_ambient_bound_of_essentialSup_le Ω u hM.le hu)
  have hTlim := ((T.continuous.tendsto u).comp hlim).norm
  have hAhalf : A / 2 < ‖T u‖ := (by linarith : A / 2 < A).trans_le hout
  obtain ⟨n, hn⟩ := (hTlim.eventually (Ioi_mem_nhds hAhalf)).exists
  let φ := φs n
  change A / 2 < ‖T (H01_test Ω φ)‖ at hn
  have hφle : eLpNorm (φ : E d → ℝ) ∞ μ ≤ ENNReal.ofReal (M + M) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (f := (φ : E d → ℝ)) (Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using hbound n x))
  have hφ : MemLp (φ : E d → ℝ) ∞ μ :=
    ⟨φ.continuous.aestronglyMeasurable, hφle.trans_lt ENNReal.ofReal_lt_top⟩
  let m := lpNorm (φ : E d → ℝ) ∞ μ
  have hmle : m ≤ M + M := by
    change lpNorm (φ : E d → ℝ) ∞ μ ≤ M + M
    rw [← toReal_eLpNorm hφ.1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hφle).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg hM.le hM.le))
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := le_antisymm h lpNorm_nonneg
    have hφzero : (φ : E d → ℝ) =ᵐ[μ] 0 := (lpNorm_eq_zero hφ (by simp)).mp hz
    have hφzeroOn : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ (Ω : Set (E d)) → φ x = 0 :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp hφzero
    have htest : H01_test Ω φ = 0 := by
      apply H01_value_injective Ω
      rw [map_zero, Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [testPairLinear_value_ae Ω φ, hφzeroOn, testPairLinear_zero_ae_compl Ω φ]
        with x hx hxi hxo
      change (testPairLinear Ω φ).1 x = 0
      by_cases hmem : x ∈ (Ω : Set (E d))
      · exact hx.trans (hxi hmem)
      · exact (hxo hmem).1
    rw [htest, map_zero, norm_zero] at hn
    linarith
  let ψ : TestFunction Ω ℝ ⊤ := m⁻¹ • φ
  have hψφ : (ψ : E d → ℝ) = m⁻¹ • (φ : E d → ℝ) := rfl
  have hψ : MemLp (ψ : E d → ℝ) ∞ μ := hψφ ▸ hφ.const_smul m⁻¹
  refine ⟨ψ, ?_, ?_⟩
  · change eLpNorm (ψ : E d → ℝ) ∞ μ = 1
    rw [← ofReal_lpNorm hψ, hψφ, lpNorm_const_smul]
    change ENNReal.ofReal (‖m⁻¹‖ * m) = 1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]
  · have heq : H01_test Ω ψ = m⁻¹ • H01_test Ω φ := by
      apply Subtype.ext
      exact (testPairLinear Ω).map_smul m⁻¹ φ
    rw [heq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), ← div_eq_inv_mul]
    have hMtwo : 0 < 2 * M := by positivity
    have hmon := (div_le_div_of_nonneg_right hn.le hMtwo.le).trans
      (div_le_div_of_nonneg_left (norm_nonneg (T (H01_test Ω φ))) hm (by linarith : m ≤ 2 * M))
    rw [div_div, show (2 : ℝ) * (2 * M) = 4 * M by ring] at hmon
    exact hmon

theorem exists_unit_smooth_simplicialRitz_lower (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (u : H01 Ω)
    {M A : ℝ} (hM : 0 < M) (hA : 0 < A)
    (hu : eLpNorm (H01_value Ω u) ∞ (volume.restrict (Ω : Set (E d))) ≤ ENNReal.ofReal M)
    (hout : A ≤ (eLpNorm (H01_value Ω (simplicialRitz hd Ω hΩ R hfinite hspace u)) ∞
      (volume.restrict (Ω : Set (E d)))).toReal) :
    ∃ ψ : TestFunction Ω ℝ ⊤,
      eLpNorm (ψ : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) = 1 ∧
      A / (4 * M) ≤ (eLpNorm
        (H01_value Ω (simplicialRitz hd Ω hΩ R hfinite hspace (H01_test Ω ψ))) ∞
        (volume.restrict (Ω : Set (E d)))).toReal := by
  simpa only [simplicialRitzLpTop_norm] using
    (exists_unit_smooth_of_bounded_H01_output Ω
      (simplicialRitzLpTop hd Ω hΩ R hfinite hspace) u hM hA hu
      ((simplicialRitzLpTop_norm hd Ω hΩ R hfinite hspace u).symm ▸ hout))

theorem exists_unit_smooth_innerSimplicialRitz_lower (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (D : Set (E d))) (u : H01 Ω)
    {M A : ℝ} (hM : 0 < M) (hA : 0 < A)
    (hu : eLpNorm (H01_value Ω u) ∞ (volume.restrict (Ω : Set (E d))) ≤ ENNReal.ofReal M)
    (hout : A ≤ (eLpNorm (H01_value Ω (innerSimplicialRitz hd Ω hΩ D h R hfinite hspace u)) ∞
      (volume.restrict (Ω : Set (E d)))).toReal) :
    ∃ ψ : TestFunction Ω ℝ ⊤,
      eLpNorm (ψ : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) = 1 ∧
      A / (4 * M) ≤ (eLpNorm
        (H01_value Ω (innerSimplicialRitz hd Ω hΩ D h R hfinite hspace (H01_test Ω ψ))) ∞
        (volume.restrict (Ω : Set (E d)))).toReal := by
  simpa only [innerSimplicialRitzLpTop_norm] using
    (exists_unit_smooth_of_bounded_H01_output Ω
      (innerSimplicialRitzLpTop hd Ω hΩ D h R hfinite hspace) u hM hA hu
      ((innerSimplicialRitzLpTop_norm hd Ω hΩ D h R hfinite hspace u).symm ▸ hout))

end RitzMain.Analysis.Sobolev
