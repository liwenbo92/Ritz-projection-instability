import RitzPk.Completion.Inputs.CatalogueEnergyBudget
import RitzMain.Realization.ScaleSelection

/-!
# Concrete retained-row norm estimates in dimensions at least three

The physical certificate gives a squared gradient estimate. For this
catalogue construction only, we weaken δ^(d-2) to δ (0<δ≤1, d≥3).
Sibling levels are even, so their square roots are exact integer powers
of 1/2. This avoids fractional-power bookkeeping while preserving every
public dimension and energy quantifier. It makes no d=2 claim and does
not replace the sharper physical scaling certificate.

The retained-row condition is proved eventually for each fixed source
constant and norm base. No uniform bound across degrees is assumed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.ScaleSelection Set Filter
open scoped Topology BigOperators

def siblingHalfLevel (row j : ℕ) : ℕ := 2^row * (2*j+1)

theorem dyadic_siblingLevel_square (row j : ℕ) :
    dyadic (siblingLevel row j) = ((1/2 : ℝ)^(siblingHalfLevel row j))^2 := by
  unfold dyadic siblingLevel siblingHalfLevel
  rw [← pow_mul]
  congr 1
  rw [pow_succ]
  ring

theorem sibling_half_power_le (row j : ℕ) :
    (1/2 : ℝ)^(siblingHalfLevel row j) ≤ ((1/2 : ℝ)^(2^row))^(j+1) := by
  rw [← pow_mul]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  exact Nat.mul_le_mul_left (2^row) (by omega : j+1 ≤ 2*j+1)

/-- A purely numerical condition on a row, before a later grading or
rate request. `B` is the gradient-NORM base, not its square. -/
def RowEnergyAdmissible (E B ε₀ : ℝ) (row : ℕ) : Prop :=
  max 1 E * B * (1/2 : ℝ)^(2^row) ≤ ε₀ * (1/2 : ℝ)^(row+2)

/-- The unchanged source squared-energy certificate implies the exact
enumeration-independent norm majorant used by the analytic constructor. -/
theorem row_norm_budget_of_squared_scaling (d row j : ℕ) (hd : 3 ≤ d)
    (t E B ε₀ : ℝ) (ht : 0 ≤ t) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hε₀ : 0 ≤ ε₀) (hε₀one : ε₀ ≤ 1)
    (hrow : RowEnergyAdmissible E B ε₀ row)
    (hphysical : t^2 ≤ (dyadic (siblingLevel row j))^(d-2) * (E*B^(j+1))^2) :
    t ≤ catalogueNormBudget ε₀ (row,j) := by
  let C : ℝ := max 1 E
  let b : ℝ := (1/2 : ℝ)^(2^row)
  let q : ℝ := B*b
  have hC : 1 ≤ C := le_max_left _ _
  have hEC : E ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hb0 : 0 ≤ b := pow_nonneg (by norm_num) _
  have hq0 : 0 ≤ q := mul_nonneg hB hb0
  have hδ0 : 0 ≤ dyadic (siblingLevel row j) := (dyadic_pos _).le
  have hδ1 : dyadic (siblingLevel row j) ≤ 1 := by
    simpa only [dyadic, pow_zero] using dyadic_le_of_le (Nat.zero_le (siblingLevel row j))
  have hdim : (dyadic (siblingLevel row j))^(d-2) ≤ dyadic (siblingLevel row j) := by
    simpa only [pow_one] using pow_le_pow_of_le_one hδ0 hδ1 (by omega : 1 ≤ d-2)
  have hsquare : t^2 ≤ ((1/2 : ℝ)^(siblingHalfLevel row j)*(E*B^(j+1)))^2 := by
    calc
      t^2 ≤ (dyadic (siblingLevel row j))^(d-2)*(E*B^(j+1))^2 := hphysical
      _ ≤ dyadic (siblingLevel row j)*(E*B^(j+1))^2 :=
        mul_le_mul_of_nonneg_right hdim (sq_nonneg _)
      _ = _ := by simp only [dyadic_siblingLevel_square, mul_pow]
  have htbound : t ≤ (1/2 : ℝ)^(siblingHalfLevel row j)*(E*B^(j+1)) :=
    (sq_le_sq₀ ht (by positivity)).mp hsquare
  have htq : t ≤ E*q^(j+1) := by
    calc
      t ≤ (1/2 : ℝ)^(siblingHalfLevel row j)*(E*B^(j+1)) := htbound
      _ ≤ b^(j+1)*(E*B^(j+1)) :=
        mul_le_mul_of_nonneg_right (sibling_half_power_le row j) (by positivity)
      _ = E*q^(j+1) := by dsimp [q]; rw [mul_pow]; ring
  have hrow' : C*q ≤ ε₀*(1/2 : ℝ)^(row+2) := by
    simpa only [RowEnergyAdmissible, C, q, b, mul_assoc] using hrow
  have hpow1 : (1/2 : ℝ)^(row+1) ≤ 1 := by
    simpa only [dyadic, pow_zero] using dyadic_le_of_le (Nat.zero_le (row+1))
  have hεpow : ε₀*(1/2 : ℝ)^(row+1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hε₀one (by positivity)).trans
      (by simpa only [one_mul] using hpow1)
  have hqhalf : q ≤ 1/2 := by
    calc
      q = 1*q := (one_mul _).symm
      _ ≤ C*q := mul_le_mul_of_nonneg_right hC hq0
      _ ≤ ε₀*(1/2 : ℝ)^(row+2) := hrow'
      _ = (ε₀*(1/2 : ℝ)^(row+1))*(1/2) := by rw [show row+2=(row+1)+1 by omega, pow_succ]; ring
      _ ≤ 1/2 := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hεpow (by norm_num : (0 : ℝ) ≤ 1/2)
  calc
    t ≤ E*q^(j+1) := htq
    _ = (E*q)*q^j := by rw [pow_succ]; ring
    _ ≤ (C*q)*q^j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEC hq0) (pow_nonneg hq0 _)
    _ ≤ (C*q)*(1/2 : ℝ)^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hq0 hqhalf j) (mul_nonneg hC0 hq0)
    _ ≤ (ε₀*(1/2 : ℝ)^(row+2))*(1/2 : ℝ)^j :=
      mul_le_mul_of_nonneg_right hrow' (by positivity)
    _ = catalogueNormBudget ε₀ (row,j) := by
      unfold catalogueNormBudget
      rw [show row+2=(row+1)+1 by omega, pow_succ, pow_succ]
      ring

private theorem two_mul_add_le_two_pow (n : ℕ) : 2*(n+4)+2 ≤ 2^(n+4) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hp : 2^(n+1+4)=2^(n+4)*2 := by
        rw [show n+1+4=(n+4)+1 by omega, pow_succ]
      rw [show n.succ+4=n+1+4 by omega, hp]
      omega

/-- Every fixed bank has a cofinal set of numerically admissible rows.
The threshold may depend on its degree and seed constants; the common
input will include all retained rows before grading is chosen. -/
theorem eventually_rowEnergyAdmissible (E B ε₀ : ℝ)
    (hB : 0 ≤ B) (hε₀ : 0 < ε₀) :
    ∀ᶠ row : ℕ in atTop, RowEnergyAdmissible E B ε₀ row := by
  let C : ℝ := max 1 E
  have hC : 0 ≤ C := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  have ht : Tendsto (fun row : ℕ => C*B*(1/2 : ℝ)^row) atTop (𝓝 0) := by
    simpa only [mul_zero, dyadic] using dyadic_tendsto_zero.const_mul (C*B)
  filter_upwards [eventually_ge_atTop 4, ht.eventually (gt_mem_nhds hε₀)] with row hrow hsmall
  have hexp : row+(row+2) ≤ 2^row := by
    have hh := two_mul_add_le_two_pow (row-4)
    have hr : row-4+4=row := Nat.sub_add_cancel hrow
    rw [hr] at hh
    omega
  change C*B*(1/2 : ℝ)^(2^row) ≤ _
  calc
    C*B*(1/2 : ℝ)^(2^row) ≤ C*B*(1/2 : ℝ)^(row+(row+2)) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp) (mul_nonneg hC hB)
    _ = (C*B*(1/2 : ℝ)^row)*(1/2 : ℝ)^(row+2) := by rw [pow_add]; ring
    _ ≤ ε₀*(1/2 : ℝ)^(row+2) :=
      mul_le_mul_of_nonneg_right hsmall.le (by positivity)

theorem rowEnergyThreshold_exists (E B ε₀ : ℝ)
    (hB : 0 ≤ B) (hε₀ : 0 < ε₀) :
    ∃ N : ℕ, ∀ row : ℕ, N ≤ row → RowEnergyAdmissible E B ε₀ row :=
  eventually_atTop.mp (eventually_rowEnergyAdmissible E B ε₀ hB hε₀)

end RitzPk.Completion.Inputs
