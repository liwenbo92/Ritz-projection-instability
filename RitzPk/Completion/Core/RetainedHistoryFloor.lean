import RitzPk.Completion.Core.PolynomialScalarClock
import Mathlib.Tactic.FieldSimp

/-!
# Scalar minimum over every retained amplifier
The public floor and three original lemmas are independent of FEM geometry.
Isolating them keeps the scalar clock proofs outside the producer modules.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open Set
open scoped Classical

/-- The full minimum over ALL creation stages. The simplified current-
stage minimum is only legal after its creation-budget proof. Older
insertions are refined by the exterior clock: omitting delta_J/delta_i
would incorrectly count their creation size as their current size. -/
def retainedHistoryFloor (δ h : ℕ → ℝ) (ρ : ℝ) (J : ℕ) : ℝ :=
  min (δ J) (sInf ((fun i => (δ J/δ i)*(h i*ρ^(i+1))) '' (Set.Iic J)))

/-- Under the preferred budget, every creation is born above its own
exterior scale. The descendant factor then cancels that birth scale. -/
theorem retainedHistoryFloor_eq_boundary (δ h : ℕ → ℝ) (ρ : ℝ)
    (hδ : ∀ i, 0 < δ i) (hbirth : ∀ i, δ i ≤ h i*ρ^(i+1)) (J : ℕ) :
    retainedHistoryFloor δ h ρ J = δ J := by
  unfold retainedHistoryFloor
  apply min_eq_left
  apply le_csInf
  · exact ⟨(δ J/δ 0)*(h 0*ρ^(0+1)), ⟨0, Nat.zero_le J, rfl⟩⟩
  · rintro x ⟨i, hi, rfl⟩
    calc
      δ J = (δ J/δ i)*δ i := by field_simp [(hδ i).ne']
      _ ≤ (δ J/δ i)*(h i*ρ^(i+1)) :=
        mul_le_mul_of_nonneg_left (hbirth i) (div_nonneg (hδ J).le (hδ i).le)

/-- Without the stronger birth invariant the full retained history still
has this lower bound.  Every older insertion is charged its actual
descendant factor, and rho^(J+1) is not discarded. -/
theorem retainedHistoryFloor_ge_weak (δ h : ℕ → ℝ) (ρ : ℝ)
    (hδ : ∀ i, 0 < δ i) (hδh : ∀ i, δ i ≤ h i)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (J : ℕ) :
    δ J*ρ^(J+1) ≤ retainedHistoryFloor δ h ρ J := by
  unfold retainedHistoryFloor
  apply le_min
  · simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hρ hρ1) (hδ J).le
  · apply le_csInf
    · exact ⟨(δ J/δ 0)*(h 0*ρ^(0+1)),⟨0,Nat.zero_le J,rfl⟩⟩
    · rintro v ⟨i,hi,rfl⟩
      have hp : ρ^(J+1) ≤ ρ^(i+1) :=
        pow_le_pow_of_le_one hρ hρ1 (Nat.add_le_add_right hi 1)
      calc
        δ J*ρ^(J+1) ≤ δ J*ρ^(i+1) :=
          mul_le_mul_of_nonneg_left hp (hδ J).le
        _ = (δ J/δ i)*(δ i*ρ^(i+1)) := by field_simp [(hδ i).ne'] <;> ring
        _ ≤ (δ J/δ i)*(h i*ρ^(i+1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hδh i) (pow_nonneg hρ _))
            (div_nonneg (hδ J).le (hδ i).le)

/-- In the one-clock case the weak floor is exact, including J=0. -/
theorem retainedHistoryFloor_one_clock (h : ℕ → ℝ) (ρ : ℝ)
    (hh : ∀ i, 0 < h i) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (J : ℕ) :
    retainedHistoryFloor h h ρ J = h J*ρ^(J+1) := by
  apply le_antisymm
  · unfold retainedHistoryFloor
    apply (min_le_right _ _).trans
    have hfinite : (((fun i => (h J/h i)*(h i*ρ^(i+1))) '' Set.Iic J) : Set ℝ).Finite :=
      (Set.finite_Iic J).image _
    have hmem : (h J/h J)*(h J*ρ^(J+1)) ∈
        ((fun i => (h J/h i)*(h i*ρ^(i+1))) '' Set.Iic J) := ⟨J,Set.self_mem_Iic,rfl⟩
    simpa only [div_self (hh J).ne',one_mul] using csInf_le hfinite.bddBelow hmem
  · exact retainedHistoryFloor_ge_weak h h ρ hh (fun _ => le_rfl) hρ hρ1 J

end RitzPk.Completion.Public
