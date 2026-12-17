import RitzPk.FitV8Trace
import RitzPk.FitV8EdgeRates
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge
open Polynomial Set Filter
open scoped Topology BigOperators
variable {q : ℕ} {a h x : ℝ}

def normalY (slope : ℝ) (plus : Bool) :=
  (if plus then (1:ℝ) else -1) / Real.sqrt (slope^2 + 2)

theorem opposite (a b : ℝ) (h : |b| ≤ 1) :
    1/2 ≤ |normalY a false - normalY b true| := by
  have ha : 0 < Real.sqrt (a^2+2) := by positivity
  have hb : 0 < Real.sqrt (b^2+2) := by positivity
  have ht : Real.sqrt (b^2+2) ≤ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ b^2+2 by positivity),abs_le.mp h]
  have hv : 1/2 ≤ 1 / Real.sqrt (b^2+2) := one_div_le_one_div_of_le hb ht
  apply le_trans _ (neg_le_abs _)
  simp only [normalY,Bool.false_eq_true,↓reduceIte,neg_div]
  linarith [one_div_pos.mpr ha]

theorem slope_le (q : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    |deriv (fun t => t^(q+1)) x| ≤ 1 := by
  rw [(hasDerivAt_pow (q+1) x).deriv,Nat.add_sub_cancel,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))]
  have bound (m : ℕ) : (m+1:ℝ)*x^m ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      push_cast
      have h : (m+1+1:ℝ)*x ≤ m+1 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m,hx.2]
      linarith [mul_le_mul_of_nonneg_right h (pow_nonneg hx.1 m)]
  simpa using bound q

theorem moving_edge (hq : 1 ≤ q) (ha : 0 ≤ a) (hh : 0 < h) (hb : node a h q ≤ 1/2) :
    ∃ U : Set (ℝ × ℝ), U.Nonempty ∧ IsOpen U ∧ ∀ Y ∈ U,
      Y.1 ∈ Ioo a (node a h q) ∧ Y.2 < 0 ∧
      let S := Icc (0:ℝ) (1/2) ×ˢ Icc (-1:ℝ) 1
      (∃ W ∈ S, IsMinOn (cost q a h Y) S W) ∧
      ∀ W ∈ S, IsMinOn (cost q a h Y) S W → 0 < W.2 ∧
        1/2 ≤ |normalY (deriv (fun x => (poly q a h).eval x) Y.1) false -
          normalY (deriv (fun x => x^(q+1)) W.1) true| := by
  obtain ⟨U,hU,ho,H⟩ := nearest hq ha hh hb
  refine ⟨U,hU,ho,?_⟩
  intro Y hY
  obtain ⟨h₁,h₂,he,hw⟩ := H Y hY
  exact ⟨h₁,h₂,he,fun W hW hm => ⟨hw W hW hm,opposite _ _ (slope_le q hW.1)⟩⟩

end RitzPk.FitV8.Edge
