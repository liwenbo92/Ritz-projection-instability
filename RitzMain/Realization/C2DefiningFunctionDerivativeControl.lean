import RitzMain.Realization.CompactC2DefiningFunction

/-! A derivative Lipschitz bound for the same defining function supplies a
fixed interpolation constant for later physical level-set constructions. -/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry
namespace HasOneSidedC2Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E}

theorem exists_compact_C2_definingFunction_with_derivative_control
    (hC2 : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω)) :
    ∃ (ρ : E → ℝ) (δ : ℝ) (L : ℝ≥0), ContDiff ℝ 2 ρ ∧ HasCompactSupport ρ ∧
      0 < δ ∧ LipschitzWith L (fderiv ℝ ρ) ∧
      (∀ x ∈ cthickening δ (frontier Ω),
        (ρ x < 0 ↔ x ∈ Ω) ∧ (ρ x = 0 ↔ x ∈ frontier Ω) ∧
        (0 < ρ x ↔ x ∉ closure Ω) ∧ (1 / 2 : ℝ) < ‖fderiv ℝ ρ x‖) ∧
      ∀ x ∈ frontier Ω, 1 ≤ fderiv ℝ ρ x (hC2.unitNormal x) := by
  obtain ⟨ρ, δ, hρ, hS, hδ, hSigns, hNormal⟩ :=
    hC2.exists_compact_C2_definingFunction_on_collar hΩ hcompact
  have hD : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hS.fderiv ℝ) hD one_ne_zero
  exact ⟨ρ, δ, L, hρ, hS, hδ, hL, hSigns, hNormal⟩

end HasOneSidedC2Boundary
end RitzMain.Geometry
