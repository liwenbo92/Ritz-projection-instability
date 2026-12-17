import RitzPk.Completion.Inputs.DisjointSeries

/-! Continuous input, two different rates. The smaller base costs no
subsequence. Recovery of the original base uses exactly the even positive
indices, with the corresponding change in the linear logarithmic bound. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology

theorem power_div_linear_lower {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (n : ℕ) (hn : 0 < n) :
    (a/b-1)*b^n ≤ a^n / (n:ℝ) := by
  let t := a/b
  have ht : 1 < t := (one_lt_div hb).mpr hba
  have h (m : ℕ) : 1+(m:ℝ)*(t-1) ≤ t^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,Nat.cast_succ]
      have h1 := mul_le_mul_of_nonneg_right ih (zero_le_one.trans ht.le)
      have h2 := mul_nonneg (show (0:ℝ) ≤ (m:ℝ) from Nat.cast_nonneg m) (sq_nonneg (t-1))
      nlinarith
  have h' : (n:ℝ)*(a/b-1) ≤ (a/b)^n := by
    exact (le_add_of_nonneg_left zero_le_one).trans (h n)
  rw [div_pow] at h'
  apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mpr
  convert (le_div_iff₀ (pow_pos hb n)).mp h' using 1 <;> ring

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem continuous_smaller_base (F : DisjointPhysicalFamily Ω k) (hd : 2 ≤ d)
    (b : ℝ) (hb : 1 < b) (hbg : b < F.γ) (j : ℕ) :
    (F.c/F.reaction)*(F.γ/b-1)*b^(j+1) ≤
      (physicalEssentialSup Ω ((F.stage j).ambientOperator Ω (F.inner j) hd
        (F.input continuousCoefficient))).toReal := by
  refine le_trans ?_ (continuous_input_same_index_growth F hd j)
  have h := mul_le_mul_of_nonneg_left
    (power_div_linear_lower (zero_lt_one.trans hb) hbg (j+1) (Nat.succ_pos _))
    (div_pos F.c_pos F.reaction_pos).le
  simpa only [Nat.cast_add,Nat.cast_one,mul_assoc,mul_div_assoc] using h

def evenStage (j : ℕ) := 2*j+1

theorem evenStage_cofinal : Tendsto evenStage atTop atTop := by
  apply tendsto_atTop.2
  intro N
  exact eventually_atTop.mpr ⟨N,fun j hj => by unfold evenStage; omega⟩

theorem evenStage_linearLog {L : ℕ → ℝ} {C : ℝ}
    (h : ∀ i, L i ≤ C*(1+(i:ℝ))) (j : ℕ) :
    L (evenStage j) ≤ (2*C)*(1+(j:ℝ)) := by
  refine (h (evenStage j)).trans_eq ?_
  unfold evenStage
  push_cast
  ring

theorem continuous_even_original_base (F : DisjointPhysicalFamily Ω k) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c*F.γ^(j+1) ≤
      (physicalEssentialSup Ω ((F.stage (evenStage j)).ambientOperator Ω
        (F.inner (evenStage j)) hd (F.input continuousCoefficient))).toReal := by
  have hg := F.γ_gt_one
  have hg0 := zero_lt_one.trans hg
  have hs := Real.sqrt_nonneg F.γ
  have hsq := Real.sq_sqrt hg0.le
  have h1 : 1 < Real.sqrt F.γ := by nlinarith
  have hlt : Real.sqrt F.γ < F.γ := by nlinarith
  refine ⟨(F.c/F.reaction)*(F.γ/Real.sqrt F.γ-1),
    mul_pos (div_pos F.c_pos F.reaction_pos)
      (sub_pos.mpr ((one_lt_div (zero_lt_one.trans h1)).mpr hlt)),?_⟩
  intro j
  have h := continuous_smaller_base F hd _ h1 hlt (evenStage j)
  rw [show evenStage j+1 = 2*(j+1) by unfold evenStage; omega,pow_mul,hsq] at h
  exact h

end RitzPk.Completion.Inputs
