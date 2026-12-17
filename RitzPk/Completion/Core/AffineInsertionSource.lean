import RitzPk.Completion.Core.AffineInsertionCertificate
import RitzPk.Completion.Core.AffineTestInterpolation
import RitzPk.Geometry.PhysicalSimilarity
import RitzMain.Realization.H01ExactUnitSmoothTransfer

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical ENNReal Distributions

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- For actual smooth tests the essential bound on the actual domain
controls the function at every point, including outside its support. -/
theorem affineTest_essential_bound_iff (φ : TestFunction D ℝ ⊤)
    (M : ℝ) (hM : 0 ≤ M) :
    eLpNorm (φ : E d → ℝ) ∞ (volume.restrict (D : Set (E d))) ≤ ENNReal.ofReal M ↔
      ∀ x, |φ x| ≤ M := by
  constructor
  · intro h
    have he : eLpNorm (H01_value D (H01_test D φ)) ∞
        (volume.restrict (D : Set (E d))) ≤ ENNReal.ofReal M := by
      change eLpNorm ((testPairLinear D φ).1 : E d → ℝ) ∞ (volume.restrict (D : Set (E d))) ≤ _
      rw [eLpNorm_congr_ae (ae_restrict_of_ae (testPairLinear_value_ae D φ))]
      exact h
    have ha : ∀ᵐ x ∂volume, ‖φ x‖ ≤ M := by
      filter_upwards [H01_ambient_bound_of_essentialSup_le D (H01_test D φ) hM he,
        testPairLinear_value_ae D φ] with x hx hv
      change H01_value D (H01_test D φ) x = φ x at hv
      simpa only [hv, Real.norm_eq_abs] using hx
    intro x
    have hh : ∀ᵐ y ∂volume, y ∈ (Set.univ : Set (E d)) → ‖φ y‖ ≤ M :=
      ha.mono (fun _ hy _ => hy)
    simpa only [Real.norm_eq_abs] using
      continuous_norm_le_on_closure_of_ae_le_on_open (φ : E d → ℝ) φ.continuous
        isOpen_univ M hh (by simp : x ∈ closure (Set.univ : Set (E d)))
  · intro h
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall
      (fun x => by simpa only [Real.norm_eq_abs] using h x))

/-- Exact essential unit norm survives every nonzero similarity. No
selected point value of a Sobolev representative is used. -/
theorem affineSimilarityTest_unit (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) (φ : TestFunction D ℝ ⊤)
    (hunit : eLpNorm (φ : E d → ℝ) ∞ (volume.restrict (D : Set (E d))) = 1) :
    eLpNorm (similarityTestFunction e c hr D φ : E d → ℝ) ∞
      (volume.restrict (similarityImageOpen e c hr D : Set (E d))) = 1 := by
  let ψ := similarityTestFunction e c hr D φ
  let N := eLpNorm (ψ : E d → ℝ) ∞
    (volume.restrict (similarityImageOpen e c hr D : Set (E d)))
  have hp : ∀ x, |φ x| ≤ 1 := (affineTest_essential_bound_iff φ 1 (by norm_num)).mp
    (by simpa only [hunit, ENNReal.ofReal_one] using (le_refl (1 : ℝ≥0∞)))
  have hN : N ≤ 1 := by
    simpa only [N, ENNReal.ofReal_one] using
      (affineTest_essential_bound_iff ψ 1 (by norm_num)).mpr
        ((similarityTestFunction_pointwise_bound_iff e c hr D φ 1).mpr hp)
  have hfinite : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hN
  have hψ : ∀ x, |ψ x| ≤ N.toReal :=
    (affineTest_essential_bound_iff ψ N.toReal ENNReal.toReal_nonneg).mp
      (by change N ≤ ENNReal.ofReal N.toReal; rw [ENNReal.ofReal_toReal hfinite])
  have hφ : ∀ x, |φ x| ≤ N.toReal :=
    (similarityTestFunction_pointwise_bound_iff e c hr D φ N.toReal).mp hψ
  have hlo := (affineTest_essential_bound_iff φ N.toReal ENNReal.toReal_nonneg).mpr hφ
  rw [hunit, ENNReal.ofReal_toReal hfinite] at hlo
  exact le_antisymm hN hlo

/-- A fixed compact support controls the actual ambient L2 gradient by
its pointwise gradient bound. The majorant is independent of a later
hierarchy level and of the containing ambient domain. -/
theorem affineTest_gradient_norm_le_fixed_support
    (φ : TestFunction D ℝ ⊤) (K : Set (E d)) (hK : IsCompact K)
    (hsupp : tsupport (φ : E d → ℝ) ⊆ K) (C : ℝ)
    (hgrad : ∀ x, ‖gradient (φ : E d → ℝ) x‖ ≤ C) :
    ‖H01_gradient D (H01_test D φ)‖ ≤ C * ‖compactIndicatorL2 K hK‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [testPairLinear_gradient_ae D φ, compactIndicatorL2_ae K hK]
    with x hx hi
  change ‖(testPairLinear D φ).2 x‖ ≤ _
  rw [hx, hi]
  by_cases hxK : x ∈ K
  · simpa only [indicator_of_mem hxK, norm_one, mul_one] using hgrad x
  · have hnot : x ∉ tsupport (φ : E d → ℝ) := fun h => hxK (hsupp h)
    simp only [indicator_of_notMem hxK, gradient,
      fderiv_of_notMem_tsupport ℝ hnot, map_zero, norm_zero, mul_zero, le_refl]

theorem affineTest_gradient_norm_le_essential_fixed_support
    (φ : TestFunction D ℝ ⊤) (K : Set (E d)) (hK : IsCompact K)
    (hsupp : tsupport (φ : E d → ℝ) ⊆ K)
    (hfinite : eLpNorm (H01_gradient D (H01_test D φ) : E d → E d) ∞
      (volume.restrict (D : Set (E d))) ≠ ⊤) (C : ℝ)
    (hbound : (eLpNorm (H01_gradient D (H01_test D φ) : E d → E d) ∞
      (volume.restrict (D : Set (E d)))).toReal ≤ C) :
    ‖H01_gradient D (H01_test D φ)‖ ≤ C * ‖compactIndicatorL2 K hK‖ := by
  have hC : 0 ≤ C := ENNReal.toReal_nonneg.trans hbound
  have ha : ∀ᵐ x ∂(volume.restrict (D : Set (E d))),
      ‖H01_gradient D (H01_test D φ) x‖ ≤ C := by
    have hn := enorm_ae_le_eLpNormEssSup
      (H01_gradient D (H01_test D φ)) (volume.restrict (D : Set (E d)))
    rw [← eLpNorm_exponent_top] at hn
    filter_upwards [hn] with x hx
    have hx' := (ENNReal.toReal_le_toReal enorm_ne_top hfinite).mpr hx
    have hxnorm : ‖H01_gradient D (H01_test D φ) x‖ ≤
        (eLpNorm (H01_gradient D (H01_test D φ) : E d → E d) ∞
          (volume.restrict (D : Set (E d)))).toReal := by
      simpa only [toReal_enorm] using hx'
    exact hxnorm.trans hbound
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(ae_restrict_iff' D.isOpen.measurableSet).mp ha,
    (H01_zero_outside D (H01_test D φ).property).2,
    testPairLinear_gradient_ae D φ, compactIndicatorL2_ae K hK] with x hx hz hg hi
  rw [hi]
  by_cases hxK : x ∈ K
  · simp only [indicator_of_mem hxK, norm_one, mul_one]
    by_cases hxD : x ∈ (D : Set (E d))
    · exact hx hxD
    · have hz₀ : H01_gradient D (H01_test D φ) x = 0 := hz hxD
      rw [hz₀, norm_zero]
      exact hC
  · change ‖(testPairLinear D φ).2 x‖ ≤ _
    rw [hg]
    have hnot : x ∉ tsupport (φ : E d → ℝ) := fun h => hxK (hsupp h)
    simp only [indicator_of_notMem hxK, gradient,
      fderiv_of_notMem_tsupport ℝ hnot, map_zero, norm_zero, mul_zero, le_refl]

/-- The exact similarity factor is paid before the fixed-support bound
is applied. This controls the actual transported test's source energy. -/
theorem affineSimilarityTest_energy_le (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    (φ : TestFunction D ℝ ⊤) (K : Set (E d)) (hK : IsCompact K)
    (hsupp : tsupport (φ : E d → ℝ) ⊆ K) (C : ℝ)
    (hgrad : ∀ x, ‖gradient (φ : E d → ℝ) x‖ ≤ C) :
    ‖H01_gradient (similarityImageOpen e c hr.ne' D)
      (H01_test _ (similarityTestFunction e c hr.ne' D φ))‖^2 ≤
        r^(d-2) * (C * ‖compactIndicatorL2 K hK‖)^2 := by
  rw [similarityTestFunction_gradient_norm_sq hd e c hr]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
  have h := affineTest_gradient_norm_le_fixed_support φ K hK hsupp C hgrad
  have hC : 0 ≤ C * ‖compactIndicatorL2 K hK‖ := (norm_nonneg _).trans h
  nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg hC (norm_nonneg (H01_gradient D (H01_test D φ))))]

/-- A canonical input gives the physical source-energy envelope directly
from its existing weak-gradient field. The fixed K can be the original
compact parent or the bounded closed outer domain. -/
theorem affineCanonical_similarity_source_energy
    (hd : 2 ≤ d) (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    {k : ℕ} {h s s₀ Cm Cz Cw Cr κ : ℝ}
    (I : CanonicalHostInput D k h s s₀ Cm Cz Cw Cr κ)
    (K : Set (E d)) (hK : IsCompact K) (hsupp : tsupport (I.w : E d → ℝ) ⊆ K) :
    ‖H01_gradient (similarityImageOpen e c hr.ne' D)
      (H01_test _ (similarityTestFunction e c hr.ne' D I.w))‖^2 ≤
        r^(d-2) * ((Cw/h) * ‖compactIndicatorL2 K hK‖)^2 := by
  rw [similarityTestFunction_gradient_norm_sq hd e c hr]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
  have hb := affineTest_gradient_norm_le_essential_fixed_support I.w K hK hsupp
    I.gradientFinite (Cw/h) I.sourceGradient
  have hC : 0 ≤ (Cw/h) * ‖compactIndicatorL2 K hK‖ := (norm_nonneg _).trans hb
  nlinarith [mul_nonneg (sub_nonneg.mpr hb)
    (add_nonneg hC (norm_nonneg (H01_gradient D (H01_test D I.w))))]

end RitzPk.Completion
