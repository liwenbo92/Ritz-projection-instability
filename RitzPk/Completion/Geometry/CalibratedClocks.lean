import RitzPk.Geometry.HostCompletion

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry

def calibratedDepth (D₀ b J : ℕ) : ℕ := 2 * (D₀ + b * J)

theorem calibratedDepth_eq (D₀ b J : ℕ) :
    calibratedDepth D₀ b J = 2 * D₀ + (2 * b) * J := by
  unfold calibratedDepth
  ring

theorem canonical_radius_bases (τ : ℝ) (D₀ b J : ℕ) :
    τ ^ calibratedDepth D₀ b J = τ ^ (2 * D₀) * (τ ^ (2 * b)) ^ J := by
  rw [calibratedDepth_eq, pow_add, pow_mul τ (2*b) J]

/-- The H10 minimum base is τ^(6b)/γ and its source **norm** base is
γ/τ^(2b). Replacing the latter by an energy bound requires a square. -/
theorem nonlinear_host_bases (τ a c C γ : ℝ) (D₀ b J : ℕ)
    (hτ : 0 < τ) (ha : 0 < a) (hγ : 0 < γ) :
    c * (τ ^ calibratedDepth D₀ b J) ^ 3 / (a * γ ^ J) =
      (c * τ ^ (6 * D₀) / a) * (τ ^ (6 * b) / γ) ^ J ∧
    C * (a * γ ^ J) / τ ^ calibratedDepth D₀ b J =
      (C * a / τ ^ (2 * D₀)) * (γ / τ ^ (2 * b)) ^ J := by
  have h := RitzPk.host_calibrated_bases τ a c C γ (2 * D₀) (2 * b) J hτ ha hγ
  rw [calibratedDepth_eq]
  simpa only [show 3 * (2 * D₀) = 6 * D₀ by omega,
    show 3 * (2 * b) = 6 * b by omega] using h

theorem squared_geometric_norm_bound (energyNorm C B : ℝ) (J : ℕ)
    (hN : 0 ≤ energyNorm) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : energyNorm ≤ C * B ^ J) :
    energyNorm ^ 2 ≤ C ^ 2 * (B ^ 2) ^ J := by
  have hpow : 0 ≤ C * B ^ J := mul_nonneg hC (pow_nonneg hB _)
  have hs : energyNorm ^ 2 ≤ (C * B ^ J) ^ 2 := by nlinarith
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm J 2] using hs

end RitzPk.Completion.Geometry
