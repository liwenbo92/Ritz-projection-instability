import RitzPk.Completion.Core.RetainedHistoryFloor
import RitzPk.Completion.Core.AvailableScaleBudgets
import Mathlib.Tactic

/-!
# Birth and grading budgets on the full retained history

A is the requested positive multiplier after absorbing the scale-independent
lower and upper metric constants. All integer stage variables start at zero.
The contraction in the minimum is charged at depth i+1, including i=0.
The geometric and source-energy lower bounds on slope can both be folded
into the arbitrary M₀. No mesh, source or instability theorem is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzPk.Completion.AvailableScales Filter
open scoped Topology

def coarse (offset step i : ℕ) := offset+step*(i+1)
def shifted (p t : ℝ) (m : ℕ) : ℕ := ⌈p*(m : ℝ)-t⌉₊
def scale (a : ℝ) (levels : ℕ → ℕ) (i : ℕ) := polynomialDyadicScale a (levels i)

theorem scale_pos {a : ℝ} (ha : 0 < a) (m : ℕ → ℕ) (i : ℕ) : 0 < scale a m i :=
  polynomialDyadicScale_pos ha _

theorem scale_exp (a : ℝ) (m : ℕ) :
    polynomialDyadicScale a m = a*exp₂ (-(m : ℝ)) := by
  rw [polynomialDyadicScale_eq_pow,exp₂_neg_nat]

theorem scale_power_exp {a : ℝ} (ha : 0 < a) (m : ℕ) (p : ℝ) :
    (polynomialDyadicScale a m)^p = a^p*exp₂ (-p*(m : ℝ)) := by
  rw [polynomialDyadicScale_rpow ha, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] <;> rfl

/-- The exact exponent comparison pays the scale unit and the multiplier.
n=0 is used precisely when the whole retained floor has been reduced to δ. -/
theorem grading_of_exponents {a A ρ ν : ℝ} (ha : 0 < a) (hA : 0 < A) (hρ : 0 < ρ)
    {m r n : ℕ}
    (h : log₂ (A*a^ν/a)+(r : ℝ)-(n : ℝ)*log₂ ρ ≤ ν*(m : ℝ)) :
    A*(polynomialDyadicScale a m)^ν ≤ polynomialDyadicScale a r*ρ^n := by
  have hex : log₂ (A*a^ν/a)+(-ν*(m : ℝ)) ≤ -(r : ℝ)+(n : ℝ)*log₂ ρ := by linarith
  have hc : 0 < A*a^ν/a := div_pos (mul_pos hA (Real.rpow_pos_of_pos ha _)) ha
  calc
    _ = a*exp₂ (log₂ (A*a^ν/a)+(-ν*(m : ℝ))) := by
      rw [scale_power_exp ha,exp₂_add,exp₂_log₂ hc]
      field_simp [ha.ne'] <;> ring
    _ ≤ a*exp₂ (-(r : ℝ)+(n : ℝ)*log₂ ρ) :=
      mul_le_mul_of_nonneg_left (exp₂_mono hex) ha.le
    _ = _ := by rw [scale_exp,exp₂_add,exp₂_nat_mul,exp₂_log₂ hρ,mul_assoc]

theorem grading_of_bare_exponents {a A ν : ℝ} (ha : 0 < a) (hA : 0 < A)
    {m r : ℕ} (h : log₂ (A*a^ν/a)+(r : ℝ) ≤ ν*(m : ℝ)) :
    A*(polynomialDyadicScale a m)^ν ≤ polynomialDyadicScale a r := by
  have hb : log₂ (A*a^ν/a)+(r : ℝ)-(0 : ℕ)*log₂ 1 ≤ ν*(m : ℝ) := by simpa using h
  simpa using grading_of_exponents ha hA (ρ := 1) zero_lt_one (n := 0) hb

theorem creation_of_excess {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) {m r n : ℕ}
    (h : -log₂ ρ*(n : ℝ) ≤ (r : ℝ)-(m : ℝ)) :
    polynomialDyadicScale a r ≤ polynomialDyadicScale a m*ρ^n := by
  have hex : -(r : ℝ) ≤ -(m : ℝ)+(n : ℝ)*log₂ ρ := by nlinarith
  rw [scale_exp,scale_exp]
  exact (mul_le_mul_of_nonneg_left (exp₂_mono hex) ha.le).trans_eq
    (by rw [exp₂_add,exp₂_nat_mul,exp₂_log₂ hρ,mul_assoc])

/-- The estimate covers *all* births through stage J. In particular it
does not discard early insertions when an output subsequence is taken. -/
theorem floor_eq_of_excess {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    {m r : ℕ → ℕ}
    (h : ∀ i, -log₂ ρ*((i+1 : ℕ) : ℝ) ≤ (r i : ℝ)-(m i : ℝ)) (J : ℕ) :
    retainedHistoryFloor (scale a r) (scale a m) ρ J = scale a r J :=
  retainedHistoryFloor_eq_boundary _ _ _ (scale_pos ha r)
    (fun i => creation_of_excess ha hρ (h i)) J

theorem coarse_cast (N M i : ℕ) :
    (coarse N M i : ℝ) = (N : ℝ)+(M : ℝ)*((i+1 : ℕ) : ℝ) := by
  simp only [coarse,Nat.cast_add,Nat.cast_mul]

theorem coarse_gap (N M i : ℕ) : coarse N M (i+1) = coarse N M i + M := by
  unfold coarse
  ring

theorem shifted_lower (p t : ℝ) (m : ℕ) :
    p*(m : ℝ)-t ≤ (shifted p t m : ℝ) := Nat.le_ceil _

theorem shifted_upper {p t : ℝ} {m : ℕ} (h : t ≤ (p-1)*(m : ℝ)) :
    (shifted p t m : ℝ) < p*(m : ℝ)-t+1 :=
  Nat.ceil_lt_add_one (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])

theorem shifted_finer {p t : ℝ} {m : ℕ} (h : t ≤ (p-1)*(m : ℝ)) :
    m ≤ shifted p t m := by
  exact Nat.cast_le.mp (show (m : ℝ) ≤ (shifted p t m : ℝ) by
    linarith [shifted_lower p t m])

/-- Ceiling cannot lose a whole coarse gap. The lower and upper real
estimates differ by strictly less than one at the earlier level. -/
theorem shifted_gap {p t : ℝ} (hp : 1 ≤ p) {m n : ℕ}
    (h : t ≤ (p-1)*(m : ℝ)) (hmn : m ≤ n) :
    shifted p t m+(n-m) ≤ shifted p t n := by
  have hdelta := mul_nonneg (sub_nonneg.mpr hp)
    (sub_nonneg.mpr (Nat.cast_le.mpr hmn : (m : ℝ) ≤ n))
  have hb : ((shifted p t m+(n-m) : ℕ) : ℝ) < ((shifted p t n+1 : ℕ) : ℝ) := by
    rw [Nat.cast_add,Nat.cast_sub hmn,Nat.cast_add,Nat.cast_one]
    linarith [shifted_upper h,shifted_lower p t n]
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp hb)

theorem shifted_birth {p t ρ : ℝ} {N M : ℕ}
    (hN : t ≤ (p-1)*(N : ℝ)) (hM : -log₂ ρ ≤ (p-1)*(M : ℝ)) (i : ℕ) :
    -log₂ ρ*((i+1 : ℕ) : ℝ) ≤
      (shifted p t (coarse N M i) : ℝ)-(coarse N M i : ℝ) := by
  have hb := shifted_lower p t (coarse N M i)
  rw [coarse_cast] at hb ⊢
  linarith [mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (i+1))]

/-- The lower slope requirement is independent of the shift and the
starting tail. The integer bound M₀ can absorb any previous energy gate. -/
theorem choose_step {b : ℝ} (hb : 0 < b) (c : ℝ) (M₀ : ℕ) :
    ∃ M : ℕ, M₀ ≤ M ∧ 1 ≤ M ∧ c < b*(M : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (c/b)
  refine ⟨N+M₀+1,by omega,by omega,?_⟩
  have hm : (N : ℝ) ≤ ((N+M₀+1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have h := (div_lt_iff₀ hb).mp (hN.trans_le hm)
  simpa only [mul_comm] using h

/-- For the universal clock, pay the *weak* minimum δ_J ρ^(J+1).
The starting shift precedes the very first retained cell. -/
theorem universal_grading {q : ℕ} {ω : ℝ → ℝ} {a A ρ ν : ℝ}
    (K : UniversalPolynomialClock q ω a) (ha : 0 < a) (hA : 0 < A)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hν : 1 < ν) (M₀ N₀ : ℕ) :
    ∃ M N : ℕ, M₀ ≤ M ∧ 1 ≤ M ∧ N₀ ≤ N ∧ -log₂ ρ < (ν-1)*(M : ℝ) ∧
      ∀ J : ℕ,
        A*(scale a (coarse N M) J)^ν ≤
          retainedHistoryFloor (scale a (K.level ∘ coarse N M)) (scale a (coarse N M)) ρ J := by
  let ε := (ν-1)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨M,hM,hMpos,hstep⟩ := choose_step hε (-log₂ ρ) M₀
  obtain ⟨T,hT⟩ := eventually_atTop.mp (K.eventual_affine_upper hε)
  obtain ⟨N,hN,_,hoff⟩ := choose_step hε (log₂ (A*a^ν/a)+ε) (N₀+T)
  have hstep' : -log₂ ρ < (ν-1)*(M : ℝ) := by
    have hεM := mul_nonneg hε.le (Nat.cast_nonneg M)
    dsimp only [ε] at *
    linarith
  refine ⟨M,N,hM,hMpos,by omega,hstep',?_⟩
  intro J
  let m := coarse N M J
  have hTm : T ≤ m := by dsimp only [m,coarse]; omega
  have hsum : log₂ (A*a^ν/a)+(K.level m : ℝ)-((J+1 : ℕ) : ℝ)*log₂ ρ ≤ ν*(m : ℝ) := by
    have hw := hT m hTm
    have he := mul_le_mul_of_nonneg_right hstep.le (Nat.cast_nonneg (J+1))
    have hm : (m : ℝ) = (N : ℝ)+(M : ℝ)*((J+1 : ℕ) : ℝ) := coarse_cast N M J
    have hsplit : ν*(m : ℝ) = (1+ε)*(m : ℝ) +
        (ε*(N : ℝ)+ε*(M : ℝ)*((J+1 : ℕ) : ℝ)) := by
      rw [hm]
      dsimp only [ε]
      ring
    linarith
  exact (grading_of_exponents ha hA hρ hsum).trans
    (retainedHistoryFloor_ge_weak _ _ _ (scale_pos ha (K.level ∘ coarse N M))
      (fun i => K.boundary_le_coarse ha.le (coarse N M i)) hρ.le hρ1 J)

/-- Literal positive column i+1. The affine extrapolation has a negative
intercept. Neither this clock nor an earlier birth is reinitialized. -/
def sibling (l i : ℕ) : ℕ := 2^l*(2*i+1)

theorem sibling_gap (l i : ℕ) : sibling l (i+1) = sibling l i+2^(l+1) := by
  unfold sibling
  rw [pow_succ]
  ring

theorem sibling_lower (l i : ℕ) : 2^l*(i+1) ≤ sibling l i :=
  Nat.mul_le_mul_left (2^l) (show i+1 ≤ 2*i+1 by omega)

theorem sibling_full_floor {a ρ s : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hs : 1 < s) (l : ℕ) (hl : -log₂ ρ ≤ (s-1)*(2 : ℝ)^l) (J : ℕ) :
    retainedHistoryFloor (scale a (shifted s 0 ∘ sibling l)) (scale a (sibling l)) ρ J =
      scale a (shifted s 0 ∘ sibling l) J := by
  apply floor_eq_of_excess ha hρ
  intro i
  have hm : (2 : ℝ)^l*((i+1 : ℕ) : ℝ) ≤ sibling l i := by
    exact_mod_cast sibling_lower l i
  have hd := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hs.le)
  have hh := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (i+1))
  simp only [Function.comp_apply]
  linarith [shifted_lower s 0 (sibling l i)]

/-- Grading is paid on an eventual part of the *original* history,
including every earlier sibling in its minimum. -/
theorem sibling_grading {a A ρ s ν : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hρ : 0 < ρ) (hs : 1 < s) (hν : s < ν) (l : ℕ)
    (hl : -log₂ ρ ≤ (s-1)*(2 : ℝ)^l) :
    ∀ᶠ J : ℕ in atTop, A*(scale a (sibling l) J)^ν ≤
      retainedHistoryFloor (scale a (shifted s 0 ∘ sibling l)) (scale a (sibling l)) ρ J := by
  obtain ⟨N,_,_,hN⟩ := choose_step (sub_pos.mpr hν) (log₂ (A*a^ν/a)+1) 0
  refine eventually_atTop.mpr ⟨N,?_⟩
  intro J hJ
  have hlevel : N ≤ sibling l J := by
    have hpos : 1 ≤ (2 : ℕ)^l := Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^l)
    have hj : J+1 ≤ 2^l*(J+1) := by simpa using Nat.mul_le_mul_right (J+1) hpos
    exact (hJ.trans (Nat.le_succ J)).trans (hj.trans (sibling_lower l J))
  have hpay := hN.trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hlevel : (N : ℝ) ≤ sibling l J) (sub_nonneg.mpr hν.le))
  rw [sibling_full_floor ha hρ hs l hl]
  apply grading_of_bare_exponents ha hA
  have hceil := shifted_upper (p := s) (m := sibling l J)
    (t := 0) (mul_nonneg (sub_nonneg.mpr hs.le) (Nat.cast_nonneg _))
  simp only [Function.comp_apply]
  linarith

end RitzPk.Completion.Public.PolynomialHistory
