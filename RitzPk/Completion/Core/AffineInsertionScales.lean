import RitzMain.Realization.ScaleSelection

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.AffineInsertionScale
open RitzMain.Analysis.ScaleSelection

def minConstant (a τ : ℝ) (A : ℕ) : ℝ := a * τ^(2*A)

def ratio (τ : ℝ) (L : ℕ) : ℝ := τ^(2*L)

def energyBase (τ : ℝ) (L : ℕ) : ℝ := (τ^(4*L))⁻¹

def energyPrefactor (η C τ : ℝ) (A d : ℕ) : ℝ :=
  η^(d-2) * (C / τ^(2*A))^2

def energyConstant (η C τ : ℝ) (A d : ℕ) : ℝ :=
  energyPrefactor η C τ A d + 1

/-- Literal depth factorization, with no dropped factor of two. -/
theorem depth_power_factor (τ : ℝ) (A L J : ℕ) :
    τ^(2*(A+L*J)) = τ^(2*A) * (τ^(2*L))^J := by
  rw [show 2*(A+L*J) = 2*A+(2*L)*J by ring, pow_add, pow_mul τ (2*L) J]

/-- The orientation is the one used to transfer the actual geometric
minimum bound into the original AffineSupply scalar fields. -/
theorem min_identity (a τ : ℝ) (A L m J : ℕ) :
    minConstant a τ A * dyadic m * (ratio τ L)^J =
      a * dyadic m * τ^(2*(A+L*J)) := by
  rw [depth_power_factor]
  unfold minConstant ratio
  ring

theorem minConstant_pos {a τ : ℝ} (A : ℕ) (ha : 0 < a) (hτ : 0 < τ) :
    0 < minConstant a τ A := mul_pos ha (pow_pos hτ _)

theorem minConstant_le_one {a τ : ℝ} (A : ℕ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    minConstant a τ A ≤ 1 := by
  calc
    a * τ^(2*A) ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hτ hτ1) ha
    _ = a := mul_one a
    _ ≤ 1 := ha1

theorem ratio_pos {τ : ℝ} (L : ℕ) (hτ : 0 < τ) : 0 < ratio τ L :=
  pow_pos hτ _

theorem ratio_lt_one {τ : ℝ} {L : ℕ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hL : 1 ≤ L) : ratio τ L < 1 := by
  have hp : τ^(2*L) ≤ τ := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one hτ.le hτ1.le (by omega : 1 ≤ 2*L)
  exact hp.trans_lt hτ1

theorem energyBase_nonneg {τ : ℝ} (L : ℕ) (hτ : 0 ≤ τ) :
    0 ≤ energyBase τ L := inv_nonneg.mpr (pow_nonneg hτ _)

theorem energyBase_pos {τ : ℝ} (L : ℕ) (hτ : 0 < τ) :
    0 < energyBase τ L := inv_pos.mpr (pow_pos hτ _)

theorem energyPrefactor_nonneg {η : ℝ} (C τ : ℝ) (A d : ℕ) (hη : 0 ≤ η) :
    0 ≤ energyPrefactor η C τ A d :=
  mul_nonneg (pow_nonneg hη _) (sq_nonneg _)

theorem energyConstant_pos {η : ℝ} (C τ : ℝ) (A d : ℕ) (hη : 0 ≤ η) :
    0 < energyConstant η C τ A d := by
  unfold energyConstant
  linarith [energyPrefactor_nonneg C τ A d hη]

theorem energyConstant_nonneg {η : ℝ} (C τ : ℝ) (A d : ℕ) (hη : 0 ≤ η) :
    0 ≤ energyConstant η C τ A d := (energyConstant_pos C τ A d hη).le

/-- E+1 supplies a nonnegative structural constant whose square bounds
E, so no square-root choice or new normalization is required. -/
theorem prefactor_le_energyConstant_sq {η : ℝ}
    (C τ : ℝ) (A d : ℕ) (hη : 0 ≤ η) :
    energyPrefactor η C τ A d ≤ (energyConstant η C τ A d)^2 := by
  unfold energyConstant
  nlinarith [energyPrefactor_nonneg C τ A d hη,
    sq_nonneg (energyPrefactor η C τ A d)]

theorem depth_square_factor (τ : ℝ) (A L J : ℕ) :
    (τ^(2*(A+L*J)))^2 = (τ^(2*A))^2 * (τ^(4*L))^J := by
  rw [depth_power_factor, mul_pow]
  congr 1
  simp only [← pow_mul]
  congr 1
  ring

/-- Exact square of the canonical inverse-scale norm envelope. It is
valid for every C; its sign is irrelevant because it is squared. -/
theorem squared_generation_identity (C τ : ℝ) (A L J : ℕ) :
    (C / τ^(2*(A+L*J)))^2 = (C / τ^(2*A))^2 * (energyBase τ L)^J := by
  unfold energyBase
  rw [div_pow, depth_square_factor, div_pow, inv_pow]
  simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

/-- The true physical similarity factor is retained exactly before the
dimension-dependent estimate is applied. -/
theorem energy_identity (η C τ : ℝ) (A L d m J : ℕ) :
    (dyadic m * η)^(d-2) * (C / τ^(2*(A+L*J)))^2 =
      energyPrefactor η C τ A d * (dyadic m)^(d-2) * (energyBase τ L)^J := by
  rw [mul_pow, squared_generation_identity]
  unfold energyPrefactor
  ring

theorem dyadic_le_one (m : ℕ) : dyadic m ≤ 1 := by
  change (1/2 : ℝ)^m ≤ 1
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem dyadic_high_dim_power (d m : ℕ) (hd : 3 ≤ d) :
    (dyadic m)^(d-2) ≤ dyadic m := by
  simpa only [pow_one] using
    pow_le_pow_of_le_one (dyadic_pos m).le (dyadic_le_one m) (by omega : 1 ≤ d-2)

/-- The exact source-energy bound has the required conservative dyadic
envelope for d>=3. No assumption η*dyadic m<=1 is used. -/
theorem energy_bound {η τ : ℝ} (C : ℝ) (A L d m J : ℕ)
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hd : 3 ≤ d) :
    (dyadic m * η)^(d-2) * (C / τ^(2*(A+L*J)))^2 ≤
      (energyConstant η C τ A d)^2 * dyadic m * (energyBase τ L)^J := by
  rw [energy_identity]
  have hE := energyPrefactor_nonneg C τ A d hη
  have hB := pow_nonneg (energyBase_nonneg L hτ) J
  calc
    energyPrefactor η C τ A d * (dyadic m)^(d-2) * (energyBase τ L)^J ≤
        energyPrefactor η C τ A d * dyadic m * (energyBase τ L)^J :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (dyadic_high_dim_power d m hd) hE) hB
    _ ≤ (energyConstant η C τ A d)^2 * dyadic m * (energyBase τ L)^J :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (prefactor_le_energyConstant_sq C τ A d hη)
          (dyadic_pos m).le) hB

/-- The actual source certificate often presents its fixed support norm
as a separate factor. It is absorbed into C without changing m or J. -/
theorem energy_bound_product {η τ : ℝ} (C N : ℝ) (A L d m J : ℕ)
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hd : 3 ≤ d) :
    (dyadic m * η)^(d-2) * ((C / τ^(2*(A+L*J))) * N)^2 ≤
      (energyConstant η (C*N) τ A d)^2 * dyadic m * (energyBase τ L)^J := by
  rw [div_mul_eq_mul_div]
  exact energy_bound (C*N) A L d m J hη hτ hd

theorem calibration {a τ η : ℝ} (C : ℝ) (A L d : ℕ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hη : 0 < η) (hL : 1 ≤ L) :
    0 < minConstant a τ A ∧ minConstant a τ A ≤ 1 ∧
    0 < ratio τ L ∧ ratio τ L < 1 ∧
    0 ≤ energyBase τ L ∧ 0 ≤ energyConstant η C τ A d ∧
    (∀ m J, minConstant a τ A * dyadic m * (ratio τ L)^J =
      a * dyadic m * τ^(2*(A+L*J))) ∧
    (3 ≤ d → ∀ m J, (dyadic m * η)^(d-2) * (C / τ^(2*(A+L*J)))^2 ≤
      (energyConstant η C τ A d)^2 * dyadic m * (energyBase τ L)^J) := by
  exact ⟨minConstant_pos A ha hτ,
    minConstant_le_one A ha.le ha1 hτ.le hτ1.le,
    ratio_pos L hτ, ratio_lt_one hτ hτ1 hL,
    energyBase_nonneg L hτ.le, energyConstant_nonneg C τ A d hη.le,
    min_identity a τ A L,
    fun hd m J => energy_bound C A L d m J hη.le hτ.le hd⟩

end RitzPk.Completion.AffineInsertionScale
