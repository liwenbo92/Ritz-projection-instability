import RitzPk.IntervalV8Ritz
noncomputable section
set_option autoImplicit false
namespace RitzPk.IntervalV8
open MeasureTheory Set Filter
open scoped ContDiff
variable {a b : ℝ} {g w φ : ℝ → ℝ}

open IntervalV5
variable {N : ℕ} {t : ℕ → ℝ} {u : ℝ → ℝ} {H : ℝ}

theorem of_Linfty (hab : a ≤ b)
    (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hw : MemLp w ⊤ (volume.restrict (Ioo a b)))
    (h₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∫ x in a..b, u x * deriv φ x) = -∫ x in a..b, g x * φ x)
    (h₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo a b →
      (∫ x in a..b, g x * deriv φ x) = -∫ x in a..b, w x * φ x) :
    WeakData a b (eLpNorm w ⊤ (volume.restrict (Ioo a b))).toReal u g w := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hu.integrable (by norm_num)),
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hg.integrable (by norm_num)),
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hw.integrable le_top),h₁,h₂,?_⟩
  rw [← ae_restrict_iff' measurableSet_Icc,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [enorm_ae_le_eLpNormEssSup w (volume.restrict (Ioo a b))] with x hx
  have hle : ‖w x‖ₑ ≤ eLpNorm w ⊤ (volume.restrict (Ioo a b)) := hx
  simpa using ENNReal.toReal_mono hw.2.ne hle

theorem interval_bound (hN : 0 < N) (ht : ∀ i, i < N → t i < t (i+1))
    (hh : ∀ i, i < N → t (i+1) - t i ≤ H)
    (hu : MemLp u 2 (volume.restrict (Ioo (t 0) (t N))))
    (hg : MemLp g 2 (volume.restrict (Ioo (t 0) (t N))))
    (hw : MemLp w ⊤ (volume.restrict (Ioo (t 0) (t N))))
    (h₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∫ x in t 0..t N, u x * deriv φ x) = -∫ x in t 0..t N, g x * φ x)
    (h₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo (t 0) (t N) →
      (∫ x in t 0..t N, g x * deriv φ x) = -∫ x in t 0..t N, w x * φ x) :
    ∃ U : ℝ → ℝ, (∀ᵐ x, x ∈ Icc (t 0) (t N) → u x = U x) ∧
      ContinuousOn U (Icc (t 0) (t N)) ∧ Solves N t g (U ∘ t) ∧
      ∀ v, Solves N t g v → (∀ i, i ≤ N → v i = U (t i)) ∧
        ∀ i, i < N → ∀ x ∈ Icc (t i) (t (i+1)),
          |U x - chord (t i) (t (i+1)) (v i) (v (i+1)) x| ≤ H^2*(eLpNorm w ⊤ (volume.restrict (Ioo (t 0) (t N)))).toReal/8 := by
  have hm : ∀ j, j ≤ N → t 0 ≤ t j := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (ht _ hj).le
  exact weak_ritz hN ht hh (of_Linfty (hm _ le_rfl) hu hg hw h₁ h₂) ENNReal.toReal_nonneg

end RitzPk.IntervalV8
