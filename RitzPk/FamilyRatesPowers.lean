import RitzPk.Completion.Inputs.Catalogue

/-!
# Exponent thresholds and exact growth factors

In the formulas below j is zero-based. The first physical generation
is J = j+1, and the half-threshold output exponent is (J+1)/2.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open Completion.Inputs
variable {γ A α : ℝ}

def halfExponent (γ A : ℝ) : ℝ := Real.log γ / (2 * Real.log A)

theorem familyThreshold (hγ : 1 < γ) (hA : 1 < A) (hg : γ^2 < A) :
    (0 < Real.log γ / Real.log A ∧ Real.log γ / Real.log A < 1/2) ∧
    (0 < halfExponent γ A ∧ halfExponent γ A < 1/4 ∧
      halfExponent γ A < Real.log γ / Real.log A) := by
  have ha := Real.log_pos hA
  have hpos := div_pos (Real.log_pos hγ) ha
  have h := Real.log_lt_log (pow_pos (zero_lt_one.trans hγ) 2) hg
  rw [Real.log_pow,Nat.cast_ofNat] at h
  have ht : Real.log γ / Real.log A < 1/2 := (div_lt_iff₀ ha).mpr (by linarith)
  have he : halfExponent γ A = (Real.log γ / Real.log A) / 2 := by
    unfold halfExponent
    ring
  rw [he]
  exact ⟨⟨hpos,ht⟩,half_pos hpos,by linarith,half_lt_self hpos⟩

theorem familyGrowthFactor (hA : 1 < A) (γ α c : ℝ) (j : ℕ) :
    c * A^α * (γ * A^(-α))^(j+1) = c * γ * (γ * A^(-α))^j := by
  have hc : A^α * A^(-α) = 1 := by
    rw [← Real.rpow_add (zero_lt_one.trans hA),add_neg_cancel,Real.rpow_zero]
  rw [pow_succ]
  calc
    _ = (A^α * A^(-α)) * (c * γ * (γ * A^(-α))^j) := by ring
    _ = _ := by rw [hc,one_mul]

theorem halfCoefficientBase (hγ : 1 < γ) (hA : 1 < A) :
    A ^ (-halfExponent γ A) = γ ^ (-(1:ℝ)/2) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hA),
    Real.rpow_def_of_pos (zero_lt_one.trans hγ)]
  congr 1
  unfold halfExponent
  field_simp [(Real.log_pos hA).ne']

theorem halfCoefficient (hγ : 1 < γ) (hA : 1 < A) (j : ℕ) :
    holderCoefficient A (halfExponent γ A) j = γ ^ (-(j:ℝ)/2) := by
  rw [holderCoefficient,halfCoefficientBase hγ hA,
    ← Real.rpow_mul_natCast (zero_lt_one.trans hγ).le]
  congr 1
  ring

theorem halfGain (hγ : 1 < γ) (hA : 1 < A) :
    γ * A ^ (-halfExponent γ A) = γ ^ ((1:ℝ)/2) := by
  have hp := zero_lt_one.trans hγ
  rw [halfCoefficientBase hγ hA]
  calc
    _ = γ^(1:ℝ) * γ^(-(1:ℝ)/2) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

theorem halfGrowthFactor (hγ : 1 < γ) (hA : 1 < A) (c : ℝ) (j : ℕ) :
    c * γ * (γ * A ^ (-halfExponent γ A))^j = c * γ ^ (((j:ℝ)+2)/2) := by
  have hp := zero_lt_one.trans hγ
  rw [halfGain hγ hA,← Real.rpow_mul_natCast hp.le,mul_assoc]
  congr 1
  calc
    _ = γ^(1:ℝ) * γ^((1/2:ℝ)*(j:ℝ)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

end RitzPk
