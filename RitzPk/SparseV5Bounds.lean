import RitzPk.SparseV5Local

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.SuppliedCofinal
open Filter Set AvailableScales SuppliedNormalized SuppliedInsertion
open RitzMain.Analysis.Sobolev
open scoped Topology Distributions ENNReal

theorem margin (P : InsertionConstants) {r ν : ℝ} (hr : r < ν) :
    ∃ δ : ℝ, 0 < δ ∧ r+δ*(-Real.log P.rho) < ν ∧
      (max (log₂ (P.normBase^2)) 0 + 2)*δ ≤ 1 / Real.log 2 := by
  let c := max (log₂ (P.normBase^2)) 0 + 2
  have hc : 0 < c := add_pos_of_nonneg_of_pos (le_max_right _ _) (by norm_num)
  have hρ := neg_pos.mpr (Real.log_neg P.rho_pos P.rho_lt_one)
  have hl := log_two_pos
  let δ := min (((ν-r)/2)/(-Real.log P.rho)) ((1/Real.log 2)/c)
  have ha := sub_pos.mpr hr
  refine ⟨δ,lt_min (by positivity) (by positivity),?_,?_⟩
  · have h : δ*(-Real.log P.rho) ≤ (ν-r)/2 := (le_div_iff₀ hρ).mp (min_le_left _ _)
    linarith
  · change c * δ ≤ _
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (min_le_right _ _)

theorem hostFloor (P : InsertionConstants) {H s δ r : ℝ} {n : ℕ}
    (hH : 0 < H) (hn : (n:ℝ) ≤ δ*Real.log (1/H))
    {a : ℝ} (ha : 0 < a) (hs : a*H^r ≤ s) :
    P.alpha*a*H^(r+δ*(-Real.log P.rho)) ≤ P.alpha*s*P.rho^n := by
  have hh : H^(δ*(-Real.log P.rho)) ≤ P.rho^n := by
    rw [Real.rpow_def_of_pos hH,← Real.rpow_natCast,Real.rpow_def_of_pos P.rho_pos,
      Real.exp_le_exp]
    rw [one_div,Real.log_inv] at hn
    linarith only [mul_le_mul_of_nonpos_left hn (Real.log_neg P.rho_pos P.rho_lt_one).le]
  rw [Real.rpow_add hH]
  have hp := P.alpha_pos
  calc
    _ = P.alpha*(a*H^r)*H^(δ*(-Real.log P.rho)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs hp.le) hh (by positivity)
      (mul_nonneg hp.le ((by positivity : 0 ≤ a*H^r).trans hs))

theorem signalFloor {H μ v g c δ Λ p : ℝ} {n : ℕ}
    (hH : 0 < H) (hn : δ*Real.log (1/H) < (n:ℝ)+1)
    (hδ : 0 < δ) (hg : 1 < g) (hc : 0 < c) (hv : c*g^n ≤ v)
    (hΛ : 0 < Λ) (hp : 0 < p) (hm : Λ*H^p ≤ μ) :
    c/g*(Λ/μ)^(δ*Real.log g/p) ≤ v := by
  have hg' := zero_lt_one.trans hg
  have hm' := (show 0 < Λ*H^p by positivity).trans_le hm
  have hlog := (Real.log_le_log (by positivity : 0 < Λ*H^p) hm)
  rw [Real.log_mul hΛ.ne' (by positivity),Real.log_rpow hH] at hlog
  have ht : Real.log (Λ/μ) ≤ p*Real.log (1/H) := by
    rw [Real.log_div hΛ.ne' hm'.ne',one_div,Real.log_inv]
    linarith
  have hl := Real.log_pos hg
  apply le_trans _ hv
  rw [div_mul_eq_mul_div,div_le_iff₀ hg',mul_assoc,← pow_succ]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Real.rpow_def_of_pos (by positivity : 0 < Λ/μ),← Real.rpow_natCast,
    Real.rpow_def_of_pos hg',Real.exp_le_exp,Nat.cast_succ]
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right ht (mul_pos hδ hl).le,
    mul_lt_mul_of_pos_right hn (mul_pos hl hp)]

end RitzPk.Completion.Public.SuppliedCofinal
