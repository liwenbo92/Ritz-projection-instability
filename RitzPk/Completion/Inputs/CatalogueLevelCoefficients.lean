import RitzPk.Completion.Inputs.OpenHostSeriesRegularity
import RitzPk.Completion.Inputs.Catalogue

/-!
# Attained normalization on an unsorted catalogue of integer levels

The physical level, not the enumeration index, determines the continuous
coefficient. Injectivity supplies finite coefficient superlevels even
after retaining rows or enumerating degrees in an arbitrary order.
The least actually retained level supplies an attained coefficient one.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open Set Filter
open scoped Topology Classical

private theorem level_has_value (level : ℕ → ℕ) : ∃ m : ℕ, ∃ j, level j = m :=
  ⟨level 0, 0, rfl⟩

def minimumLevel (level : ℕ → ℕ) : ℕ := Nat.find (level_has_value level)

theorem minimumLevel_attained (level : ℕ → ℕ) : ∃ j, level j = minimumLevel level :=
  Nat.find_spec (level_has_value level)

theorem minimumLevel_le (level : ℕ → ℕ) (j : ℕ) : minimumLevel level ≤ level j :=
  Nat.find_min' (level_has_value level) ⟨j, rfl⟩

theorem minimumLevel_pos (level : ℕ → ℕ) (hpos : ∀ j, 0 < level j) :
    0 < minimumLevel level := by
  obtain ⟨j, hj⟩ := minimumLevel_attained level
  rw [← hj]
  exact hpos j

def levelCoefficient (level : ℕ → ℕ) (j : ℕ) : ℝ :=
  (minimumLevel level : ℝ) / (level j : ℝ)

theorem levelCoefficient_pos (level : ℕ → ℕ) (hpos : ∀ j, 0 < level j) (j : ℕ) :
    0 < levelCoefficient level j :=
  div_pos (by exact_mod_cast minimumLevel_pos level hpos) (by exact_mod_cast hpos j)

theorem levelCoefficient_range (level : ℕ → ℕ) (hpos : ∀ j, 0 < level j) (j : ℕ) :
    0 ≤ levelCoefficient level j ∧ levelCoefficient level j ≤ 1 := by
  refine ⟨(levelCoefficient_pos level hpos j).le, ?_⟩
  unfold levelCoefficient
  apply (div_le_iff₀ (by exact_mod_cast hpos j : (0 : ℝ) < level j)).mpr
  simpa only [one_mul] using
    (show (minimumLevel level : ℝ) ≤ (level j : ℝ) by exact_mod_cast minimumLevel_le level j)

theorem levelCoefficient_attains_one (level : ℕ → ℕ) (hpos : ∀ j, 0 < level j) :
    ∃ j, levelCoefficient level j = 1 := by
  obtain ⟨j, hj⟩ := minimumLevel_attained level
  refine ⟨j, ?_⟩
  unfold levelCoefficient
  rw [hj]
  exact div_self (ne_of_gt (by exact_mod_cast minimumLevel_pos level hpos))

theorem levelCoefficient_finite_superlevels (level : ℕ → ℕ)
    (hpos : ∀ j, 0 < level j) (hinj : Function.Injective level) :
    FiniteCoefficientSuperlevels (levelCoefficient level) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((minimumLevel level : ℝ) / ε)
  have hfinite : (level ⁻¹' Set.Iio N).Finite :=
    Set.Finite.preimage hinj.injOn (Set.finite_Iio N)
  apply hfinite.subset
  intro j hj
  have hj0 : (0 : ℝ) < level j := by exact_mod_cast hpos j
  have hc : ε ≤ (minimumLevel level : ℝ) / (level j : ℝ) := by
    change ε ≤ |levelCoefficient level j| at hj
    rw [abs_of_pos (levelCoefficient_pos level hpos j)] at hj
    exact hj
  have hmul : ε * (level j : ℝ) ≤ minimumLevel level := (le_div_iff₀ hj0).mp hc
  have hbound : (level j : ℝ) ≤ (minimumLevel level : ℝ) / ε :=
    (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hmul)
  change level j < N
  exact_mod_cast hbound.trans_lt hN

/-- The odd part and the power of two identify a sibling row uniquely.
This small arithmetic proof is independent of an enumeration procedure. -/
theorem odd_power_two_unique (r s i j : ℕ)
    (h : 2^r * (2*i+1) = 2^s * (2*j+1)) : r = s ∧ i = j := by
  induction r generalizing s with
  | zero =>
      cases s with
      | zero => simp only [pow_zero, one_mul] at h; exact ⟨rfl, by omega⟩
      | succ s =>
          have he : 2*i+1 = 2*(2^s*(2*j+1)) := by
            calc
              _ = 2^0*(2*i+1) := by simp
              _ = 2^(s+1)*(2*j+1) := h
              _ = _ := by rw [pow_succ]; ring
          omega
  | succ r ih =>
      cases s with
      | zero =>
          have he : 2*(2^r*(2*i+1)) = 2*j+1 := by
            calc
              _ = 2^(r+1)*(2*i+1) := by rw [pow_succ]; ring
              _ = 2^0*(2*j+1) := h
              _ = _ := by simp
          omega
      | succ s =>
          have he : 2*(2^r*(2*i+1)) = 2*(2^s*(2*j+1)) := by
            calc
              _ = 2^(r+1)*(2*i+1) := by rw [pow_succ]; ring
              _ = 2^(s+1)*(2*j+1) := h
              _ = _ := by rw [pow_succ]; ring
          have he' : 2^r*(2*i+1) = 2^s*(2*j+1) := by omega
          obtain ⟨hrs, hij⟩ := ih s he'
          exact ⟨congrArg Nat.succ hrs, hij⟩

theorem siblingLevel_positive (row j : ℕ) : 0 < siblingLevel row j := by
  unfold siblingLevel
  positivity

theorem siblingLevel_pair_injective :
    Function.Injective (fun p : ℕ × ℕ => siblingLevel p.1 p.2) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  have hparts := odd_power_two_unique (r+1) (s+1) i j h
  apply Prod.ext
  · exact Nat.succ.inj hparts.1
  · exact hparts.2

/-- Retaining entries, or choosing another injective enumeration of
them, preserves physical host separation and the coefficient proof. -/
theorem enumeratedSiblingLevel_injective (address : ℕ → ℕ × ℕ)
    (ha : Function.Injective address) :
    Function.Injective (fun j => siblingLevel (address j).1 (address j).2) :=
  siblingLevel_pair_injective.comp ha

theorem enumeratedSiblingCoefficient_superlevels (address : ℕ → ℕ × ℕ)
    (ha : Function.Injective address) :
    FiniteCoefficientSuperlevels
      (levelCoefficient (fun j => siblingLevel (address j).1 (address j).2)) :=
  levelCoefficient_finite_superlevels _
    (fun j => siblingLevel_positive _ _) (enumeratedSiblingLevel_injective address ha)

end RitzPk.Completion.Inputs
