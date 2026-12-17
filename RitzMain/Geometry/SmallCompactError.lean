import RitzMain.Geometry.BoundedExtension
import RitzMain.Geometry.NearIdentity

/-!
Connect the bounded compact extension to the ambient homeomorphism construction.
The error bounds are genuine hypotheses on an error field over a bounded set;
their derivation from the C2 triangulation/interpolant remains a separate task.
-/

set_option autoImplicit false
open scoped NNReal
open Set Metric Function

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_small_compact_error_extension :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (s : Set E), Bornology.IsBounded s →
      ∃ R : ℝ, 0 < R ∧ ∀ A B : ℝ≥0, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ H : ℝ≥0, H ≤ δ →
        ∀ g : E → E, LipschitzOnWith (A * H) g s →
          (∀ x ∈ s, ‖g x‖ ≤ ((B * H^2 : ℝ≥0) : ℝ)) →
          ∃ (e : E → E) (k : ℝ≥0), EqOn e g s ∧
            (∀ x, ‖e x‖ ≤ ((C * B * H^2 : ℝ≥0) : ℝ)) ∧
            LipschitzWith k e ∧ k ≤ C * (A + B) * H ∧ k < 1/2 ∧
            HasCompactSupport e ∧ tsupport e ⊆ closedBall (0 : E) (R + 1) := by
  obtain ⟨C, hC, hext⟩ := exists_uniform_compact_lipschitz_extension_constant (E := E)
  refine ⟨C, hC, ?_⟩
  intro s hs
  obtain ⟨R, hR, hRext⟩ := hext s hs
  refine ⟨R, hR, ?_⟩
  intro A B
  let q : ℝ≥0 := 4 * C * (A + B + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  let δ : ℝ≥0 := min 1 q⁻¹
  have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr hq)
  refine ⟨δ, hδ, ?_⟩
  intro H hH g hg hMg
  obtain ⟨e, heg, hne, he, hsupport, hsupp⟩ := hRext g (A * H) (B * H^2) hg hMg
  let k : ℝ≥0 := C * (A * H + B * H^2)
  have hH1 : H ≤ 1 := hH.trans (min_le_left _ _)
  have hHq : H ≤ q⁻¹ := hH.trans (min_le_right _ _)
  have hqH : q * H ≤ 1 := by
    calc
      q * H ≤ q * q⁻¹ := mul_le_mul_left' hHq q
      _ = 1 := mul_inv_cancel₀ hq.ne'
  have hkbound : k ≤ C * (A + B) * H := by
    dsimp only [k]
    have hH2 : H^2 ≤ H := by
      simpa only [pow_two, mul_one] using (mul_le_mul_left' hH1 H)
    calc
      C * (A * H + B * H^2) ≤ C * (A * H + B * H) := by gcongr
      _ = C * (A + B) * H := by ring
  have hkhalf : k < 1/2 := by
    have hqHr : 4 * (C : ℝ) * ((A : ℝ) + (B : ℝ) + 1) * (H : ℝ) ≤ 1 := by
      exact_mod_cast hqH
    have hkr : (k : ℝ) ≤ (C : ℝ) * ((A : ℝ) + (B : ℝ)) * (H : ℝ) := by
      exact_mod_cast hkbound
    change (k : ℝ) < ((1/2 : ℝ≥0) : ℝ)
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    nlinarith [mul_nonneg C.coe_nonneg H.coe_nonneg]
  refine ⟨e, k, heg, ?_, he, hkbound, hkhalf, hsupport, hsupp⟩
  intro x
  simpa only [mul_assoc] using hne x

end RitzMain.Geometry
