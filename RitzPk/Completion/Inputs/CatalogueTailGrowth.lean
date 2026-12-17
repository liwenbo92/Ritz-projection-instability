import RitzPk.Completion.Inputs.CatalogueRetainedRows
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Linear tail selection restores the original exponential base

The catalogue is fixed first. For a selected retained row, one chooses
only its tail offset N and reads entries j=2J+N already in that catalogue.
The minimum-level normalization and the original growth base are kept.
The estimate holds for every larger tail offset, so the same choice can
also meet subsequent scalar grading and fineness requirements.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open Set Filter
open scoped Topology

theorem sibling_linear_tail_growth (c γ : ℝ) (hc : 0 < c) (hγ : 1 < γ) (row : ℕ) :
    ∃ N : ℕ, ∀ N' : ℕ, N ≤ N' → ∀ J : ℕ,
      γ^J ≤ (c / (siblingLevel row (2*J+N') : ℝ)) * γ^(2*J+N'+1) := by
  let K : ℝ := (2 : ℝ)^(row+3)
  have hK : 0 < K := pow_pos (by norm_num) _
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)/γ^n) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hγ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (div_pos hc hK)))
  refine ⟨N, ?_⟩
  intro N' hNN J
  have hq : N ≤ J+N'+1 := by omega
  have hlinear : K*(J+N'+1 : ℝ) < c*γ^(J+N'+1) := by
    have h := (div_lt_div_iff₀ (pow_pos hγ0 (J+N'+1)) hK).mp (hN (J+N'+1) hq)
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h
  have hden : (siblingLevel row (2*J+N') : ℝ) ≤ K*(J+N'+1 : ℝ) := by
    have hK' : K=4*(2 : ℝ)^(row+1) := by
      dsimp [K]
      rw [show row+3=(row+1)+2 by omega, pow_add]
      norm_num
      ring
    rw [hK']
    simp only [siblingLevel, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one]
    have hp : 0 ≤ (2 : ℝ)^(row+1) := (pow_pos (by norm_num) _).le
    nlinarith [mul_nonneg hp (Nat.cast_nonneg N')]
  have hm : (0 : ℝ) < (siblingLevel row (2*J+N') : ℝ) := by
    exact_mod_cast siblingLevel_positive row (2*J+N')
  have hmSignal : (siblingLevel row (2*J+N') : ℝ) ≤ c*γ^(J+N'+1) :=
    hden.trans hlinear.le
  have hmult := mul_le_mul_of_nonneg_right hmSignal (pow_nonneg hγ0.le J)
  have hexp : γ^(J+N'+1)*γ^J=γ^(2*J+N'+1) := by
    rw [← pow_add]
    congr 1
    omega
  have hproduct : γ^J*(siblingLevel row (2*J+N') : ℝ) ≤ c*γ^(2*J+N'+1) := by
    calc
      γ^J*(siblingLevel row (2*J+N') : ℝ) =
          (siblingLevel row (2*J+N') : ℝ)*γ^J := mul_comm _ _
      _ ≤ (c*γ^(J+N'+1))*γ^J := hmult
      _ = c*γ^(2*J+N'+1) := by rw [mul_assoc,hexp]
  have hdiv := (le_div_iff₀ hm).mpr hproduct
  simpa only [div_mul_eq_mul_div] using hdiv

/-- Read the selected tail from the same previously enumerated retained
catalogue. The normalization is attained elsewhere in that catalogue;
there is no row-dependent renormalization of the common input. -/
theorem retainedCoefficient_linear_tail_growth (shift : ℕ → ℕ)
    (γ : ℝ) (hγ : 1 < γ) (s t : ℕ) :
    ∃ N : ℕ, ∀ N' : ℕ, N ≤ N' → ∀ J : ℕ,
      γ^J ≤ levelCoefficient (retainedLevel shift)
        (catalogueEncode s t (2*J+N')) * γ^(2*J+N'+1) := by
  have hc : (0 : ℝ) < minimumLevel (retainedLevel shift) := by
    exact_mod_cast minimumLevel_pos _ (retainedLevel_positive shift)
  obtain ⟨N, hN⟩ := sibling_linear_tail_growth
    (minimumLevel (retainedLevel shift) : ℝ) γ hc hγ (retainedRow shift s t)
  refine ⟨N, ?_⟩
  intro N' hNN J
  simpa only [levelCoefficient, retainedLevel_encode] using hN N' hNN J

end RitzPk.Completion.Inputs
