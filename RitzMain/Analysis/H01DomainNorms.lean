import RitzMain.Analysis.IntrinsicH01

/-!
Actual restricted-domain norm and weak-gradient identities for the test
closures. In particular the inner-domain zero extension preserves its
essential L∞ norm on the true OUTER domain, not just on all ambient space.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped Distributions ENNReal

variable {d : ℕ}

theorem eLpNorm_eq_restrict_of_ae_zero_outside {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} (s : Set α) (hs : MeasurableSet s)
    (f : α → F) (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm f p (μ.restrict s) := by
  have he : f =ᵐ[μ] s.indicator f := by
    filter_upwards [hf] with x hx
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
    · rw [indicator_of_notMem hxs, hx hxs]
  rw [eLpNorm_congr_ae he, eLpNorm_indicator_eq_eLpNorm_restrict hs]

theorem H01_value_eLpNorm_eq_restrict (Ω : TopologicalSpace.Opens (E d))
    (u : H01 Ω) (p : ℝ≥0∞) :
    eLpNorm (H01_value Ω u) p volume =
      eLpNorm (H01_value Ω u) p (volume.restrict (Ω : Set (E d))) :=
  eLpNorm_eq_restrict_of_ae_zero_outside (Ω : Set (E d)) Ω.isOpen.measurableSet
    _ (H01_zero_outside Ω u.property).1 p

theorem H01_gradient_eLpNorm_eq_restrict (Ω : TopologicalSpace.Opens (E d))
    (u : H01 Ω) (p : ℝ≥0∞) :
    eLpNorm (H01_gradient Ω u) p volume =
      eLpNorm (H01_gradient Ω u) p (volume.restrict (Ω : Set (E d))) :=
  eLpNorm_eq_restrict_of_ae_zero_outside (Ω : Set (E d)) Ω.isOpen.measurableSet
    _ (H01_zero_outside Ω u.property).2 p

/-- Actual weak gradients on the stated open domain, with its actual
restricted Lebesgue integrals and all smooth compactly supported tests. -/
theorem H01_integral_gradient_test (Ω : TopologicalSpace.Opens (E d))
    (u : H01 Ω) (φ : TestFunction Ω ℝ ⊤) (v : E d) :
    (∫ x in (Ω : Set (E d)), H01_value Ω u x * fderiv ℝ φ x v) =
      -(∫ x in (Ω : Set (E d)), inner ℝ (H01_gradient Ω u x) v * φ x) := by
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, fun _ _ => trivial⟩
  have ht := (hasWeakGradientL2_iff_integral (u : GraphL2 d)).mp
    (H01_hasWeakGradientL2 Ω u.property) ψ v
  change (∫ x : E d, H01_value Ω u x * fderiv ℝ φ x v) =
    -(∫ x : E d, inner ℝ (H01_gradient Ω u x) v * φ x) at ht
  have hzero := H01_zero_outside Ω u.property
  have hl : (∫ x in (Ω : Set (E d)), H01_value Ω u x * fderiv ℝ φ x v) =
      ∫ x : E d, H01_value Ω u x * fderiv ℝ φ x v := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hzero.1] with x hx hxs
    change (u : GraphL2 d).1 x * fderiv ℝ φ x v = 0
    rw [hx hxs, zero_mul]
  have hr : (∫ x in (Ω : Set (E d)), inner ℝ (H01_gradient Ω u x) v * φ x) =
      ∫ x : E d, inner ℝ (H01_gradient Ω u x) v * φ x := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hzero.2] with x hx hxs
    change inner ℝ ((u : GraphL2 d).2 x) v * φ x = 0
    rw [hx hxs, inner_zero_left, zero_mul]
  rw [hl, hr]
  exact ht

/-- The true outer-domain essential norm equals the inner-domain norm,
for every exponent, in particular for p=∞. -/
theorem intrinsicH01ExtendInto_restricted_eLpNorm
    {D Ω : TopologicalSpace.Opens (E d)} (h : D ≤ Ω) (u : intrinsicH01 D) (p : ℝ≥0∞) :
    eLpNorm (H01_value Ω (intrinsicH01ExtendInto h u)) p
        (volume.restrict (Ω : Set (E d))) =
      eLpNorm (u : RestrictedGraphL2 D).1 p (volume.restrict (D : Set (E d))) := by
  rw [← H01_value_eLpNorm_eq_restrict]
  exact intrinsicH01ExtendInto_eLpNorm h u p

/-- The corresponding guarded real essential-supremum identity on Ω. -/
theorem intrinsicH01ExtendInto_restricted_essentialSup
    {D Ω : TopologicalSpace.Opens (E d)} (h : D ≤ Ω) (u : intrinsicH01 D)
    (hu : eLpNorm (u : RestrictedGraphL2 D).1 ∞ (volume.restrict (D : Set (E d))) ≠ ⊤) :
    eLpNorm (H01_value Ω (intrinsicH01ExtendInto h u)) ∞
        (volume.restrict (Ω : Set (E d))) ≠ ⊤ ∧
      (eLpNorm (H01_value Ω (intrinsicH01ExtendInto h u)) ∞
        (volume.restrict (Ω : Set (E d)))).toReal =
        (eLpNorm (u : RestrictedGraphL2 D).1 ∞ (volume.restrict (D : Set (E d)))).toReal := by
  rw [intrinsicH01ExtendInto_restricted_eLpNorm]
  exact ⟨hu, rfl⟩

end RitzMain.Analysis.Sobolev
