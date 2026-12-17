import RitzPk.Geometry.HostCompletion
import RitzPk.Certificates.PhysicalProfiles

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped ENNReal Distributions
variable {d : ℕ}

def positiveLiftTest (D : TopologicalSpace.Opens (E d))
    (σ : ℝ) (w χ : TestFunction D ℝ ⊤) : TestFunction D ℝ ⊤ :=
  (1 / 2 : ℝ) • (σ • w + χ)

theorem positiveLiftTest_apply (D : TopologicalSpace.Opens (E d))
    (σ : ℝ) (w χ : TestFunction D ℝ ⊤) (x : E d) :
    positiveLiftTest D σ w χ x = (σ * w x + χ x) / 2 := by
  simp [positiveLiftTest, smul_eq_mul, div_eq_mul_inv]
  ring

theorem positiveLift_pointwise (D : TopologicalSpace.Opens (E d))
    (σ : ℝ) (w χ : TestFunction D ℝ ⊤)
    (hσ : |σ| = 1) (hw : ∀ x, |w x| ≤ 1)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hflat : ∀ x ∈ tsupport (w : E d → ℝ), χ x = 1) :
    ∀ x, 0 ≤ positiveLiftTest D σ w χ x ∧ positiveLiftTest D σ w χ x ≤ 1 := by
  intro x
  rw [positiveLiftTest_apply]
  by_cases hx : w x = 0
  · rw [hx, mul_zero, zero_add]
    constructor <;> linarith [(hχ x).1, (hχ x).2]
  · have hsupport : x ∈ tsupport (w : E d → ℝ) := subset_tsupport _ hx
    rw [hflat x hsupport]
    have hab : |σ * w x| ≤ 1 := by rw [abs_mul, hσ, one_mul]; exact hw x
    obtain ⟨hl, hu⟩ := abs_le.mp hab
    constructor <;> linarith

theorem positiveLift_essential_unit (D : TopologicalSpace.Opens (E d))
    (σ : ℝ) (w χ : TestFunction D ℝ ⊤)
    (hσ : |σ| = 1) (hw : ∀ x, |w x| ≤ 1)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hflat : ∀ x ∈ tsupport (w : E d → ℝ), χ x = 1)
    (hpeak : ∃ x, σ * w x = 1) :
    eLpNorm (positiveLiftTest D σ w χ : E d → ℝ) ∞
      (volume.restrict (D : Set (E d))) = 1 := by
  have hb := positiveLift_pointwise D σ w χ hσ hw hχ hflat
  apply smooth_unit_essential D (positiveLiftTest D σ w χ)
  · intro x
    rw [abs_of_nonneg (hb x).1]
    exact (hb x).2
  · obtain ⟨x, hx⟩ := hpeak
    have hwx : w x ≠ 0 := by intro h; rw [h, mul_zero] at hx; norm_num at hx
    refine ⟨x, ?_⟩
    rw [positiveLiftTest_apply, hx, hflat x (subset_tsupport _ hwx)]
    norm_num

theorem positiveLift_support (D : TopologicalSpace.Opens (E d))
    (σ : ℝ) (w χ : TestFunction D ℝ ⊤) (K : Set (E d))
    (hK : IsClosed K) (hw : tsupport (w : E d → ℝ) ⊆ K)
    (hχ : tsupport (χ : E d → ℝ) ⊆ K) :
    tsupport (positiveLiftTest D σ w χ : E d → ℝ) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hnot
  have hw0 : w x = 0 := by
    by_contra h
    exact hnot (hw (subset_tsupport _ h))
  have hχ0 : χ x = 0 := by
    by_contra h
    exact hnot (hχ (subset_tsupport _ h))
  exact hx (by simp [positiveLiftTest_apply, hw0, hχ0])

/-- The support datum concerns the actual weak gradient. An analytic
locality lemma obtains it from an actual supported representative. -/
structure SupportedDual (D : TopologicalSpace.Opens (E d)) (z : H01 D)
    (K : Set (E d)) : Prop where
  valueZero : ∀ᵐ x ∂volume, x ∉ K → H01_value D z x = 0
  gradientZero : ∀ᵐ x ∂volume, x ∉ K → H01_gradient D z x = 0

theorem cutoff_pairing_zero (D : TopologicalSpace.Opens (E d))
    (z : H01 D) (χ : TestFunction D ℝ ⊤) (K : Set (E d))
    (hz : SupportedDual D z K)
    (hflat : ∀ᵐ x ∂volume, x ∈ K → H01_gradient D (H01_test D χ) x = 0) :
    H01_dirichlet D (H01_test D χ) z = 0 := by
  rw [H01_dirichlet_eq_integral]
  have hzero : (fun x : E d => inner ℝ
      (H01_gradient D (H01_test D χ) x) (H01_gradient D z x)) =ᵐ[volume]
      (fun _ => 0) := by
    filter_upwards [hz.gradientZero, hflat] with x hx hc
    by_cases h : x ∈ K
    · rw [hc h, inner_zero_left]
    · rw [hx h, inner_zero_right]
  rw [integral_congr_ae hzero, integral_zero]

/-- Both source and dual receive the sign. The returned signal is
exactly half the original signed signal, not merely an absolute bound. -/
theorem positiveLift_pairing (D : TopologicalSpace.Opens (E d))
    (σ : ℝ) (w χ : TestFunction D ℝ ⊤) (z : H01 D)
    (hσ : |σ| = 1) (hzero : H01_dirichlet D (H01_test D χ) z = 0) :
    H01_dirichlet D (H01_test D (positiveLiftTest D σ w χ)) (σ • z) =
      H01_dirichlet D (H01_test D w) z / 2 := by
  have hσsq : σ * σ = 1 := by
    nlinarith [sq_abs σ]
  have hsign (u : H01 D) : H01_dirichlet D u (σ • z) =
      σ * H01_dirichlet D u z := by
    simp only [H01_dirichlet, map_smul, real_inner_smul_right]
  rw [hsign]
  change σ * testDirichletLinear D z (positiveLiftTest D σ w χ) = _
  rw [positiveLiftTest, map_smul, map_add, map_smul]
  change σ * ((1/2 : ℝ) * (σ * H01_dirichlet D (H01_test D w) z +
    H01_dirichlet D (H01_test D χ) z)) = _
  rw [hzero]
  calc
    _ = (σ * σ) * H01_dirichlet D (H01_test D w) z / 2 := by ring
    _ = _ := by rw [hσsq, one_mul]

theorem positiveLift_gradient_norm (D : TopologicalSpace.Opens (E d))
    (σ : ℝ) (w χ : TestFunction D ℝ ⊤) (hσ : |σ| = 1) :
    ‖H01_gradient D (H01_test D (positiveLiftTest D σ w χ))‖ ≤
      (‖H01_gradient D (H01_test D w)‖ +
        ‖H01_gradient D (H01_test D χ)‖) / 2 := by
  change ‖H01_gradient D (testInH01Linear D ((1/2 : ℝ) • (σ • w + χ)))‖ ≤ _
  simp only [map_smul, map_add, norm_smul, Real.norm_eq_abs]
  have h := norm_add_le (σ • H01_gradient D (H01_test D w))
    (H01_gradient D (H01_test D χ))
  change ‖σ • H01_gradient D (testInH01Linear D w) + H01_gradient D (testInH01Linear D χ)‖ ≤
    ‖σ • H01_gradient D (testInH01Linear D w)‖ + ‖H01_gradient D (testInH01Linear D χ)‖ at h
  rw [norm_smul, Real.norm_eq_abs, hσ, one_mul] at h
  norm_num
  simpa only [one_div, inv_mul_eq_div] using! mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/2)

theorem signed_dual_reaction (D : TopologicalSpace.Opens (E d))
    (σ : ℝ) (z v : H01 D) (hσ : |σ| = 1) :
    |H01_dirichlet D v (σ • z)| = |H01_dirichlet D v z| := by
  simp only [H01_dirichlet, map_smul, real_inner_smul_right, abs_mul, hσ, one_mul]

end RitzPk.Completion.Geometry
