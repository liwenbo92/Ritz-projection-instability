import RitzPk.Completion.Core.PhysicalFamilies
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.AvailableScales
open Filter
open scoped Topology

def log₂ (x : ℝ) : ℝ := Real.log x / Real.log 2
def exp₂ (x : ℝ) : ℝ := Real.exp (Real.log 2*x)

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem exp₂_pos (x : ℝ) : 0 < exp₂ x := Real.exp_pos _
theorem exp₂_mono {x y : ℝ} (h : x ≤ y) : exp₂ x ≤ exp₂ y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h log_two_pos.le)
theorem exp₂_add (x y : ℝ) : exp₂ (x+y) = exp₂ x*exp₂ y := by
  simp only [exp₂,mul_add,Real.exp_add]
theorem exp₂_neg (x : ℝ) : exp₂ (-x) = (exp₂ x)⁻¹ := by
  simp only [exp₂,mul_neg,Real.exp_neg]
theorem exp₂_log₂ {x : ℝ} (hx : 0 < x) : exp₂ (log₂ x) = x := by
  unfold exp₂ log₂
  have hcancel : Real.log 2*(Real.log x/Real.log 2) = Real.log x := by
    field_simp [log_two_pos.ne']
  rw [hcancel,Real.exp_log hx]
theorem exp₂_nat (n : ℕ) : exp₂ (n : ℝ) = (2 : ℝ)^n := by
  rw [exp₂,mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
theorem exp₂_neg_nat (n : ℕ) : exp₂ (-(n : ℝ)) = (1/2 : ℝ)^n := by
  rw [exp₂_neg,exp₂_nat]
  simp only [one_div,inv_pow]

theorem exp₂_nat_mul (n : ℕ) (x : ℝ) : exp₂ ((n : ℝ)*x) = (exp₂ x)^n := by
  unfold exp₂
  rw [show Real.log 2*((n : ℝ)*x) = (n : ℝ)*(Real.log 2*x) by ring]
  exact Real.exp_nat_mul _ _

theorem exp₂_log₂_mul {x : ℝ} (hx : 0 < x) (a : ℝ) :
    exp₂ (log₂ x*a) = x^a := by
  rw [Real.rpow_def_of_pos hx]
  unfold exp₂ log₂
  congr 1
  field_simp [log_two_pos.ne']

theorem recover_smaller_scale {H h : ℝ} (hH : 0 < H) (hh : 0 < h) :
    H*exp₂ (-log₂ (H/h)) = h := by
  rw [exp₂_neg,exp₂_log₂ (div_pos hH hh)]
  field_simp

theorem split_host_log {ell H delta : ℝ}
    (hell : 0 < ell) (hH : 0 < H) (hdelta : 0 < delta) :
    log₂ (ell/H)+log₂ (H/delta) = log₂ (ell/delta) := by
  unfold log₂
  rw [Real.log_div hell.ne' hH.ne',Real.log_div hH.ne' hdelta.ne',
    Real.log_div hell.ne' hdelta.ne']
  ring

theorem log₂_nonneg_of_ratio {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    0 ≤ log₂ (x/y) := by
  exact div_nonneg (Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa using hxy))) log_two_pos.le

/-- The logarithmic target includes the fixed length unit. -/
theorem polynomial_target_identity {ell H Λ : ℝ}
    (hell : 0 < ell) (hH : 0 < H) (hΛ : 0 < Λ) (ν : ℝ) :
    H*exp₂ (log₂ (Λ*ell^(ν-1))-(ν-1)*log₂ (ell/H)) = Λ*H^ν := by
  calc
    H*exp₂ (log₂ (Λ*ell^(ν-1))-(ν-1)*log₂ (ell/H)) =
        Real.exp (Real.log H + Real.log 2 *
          (log₂ (Λ*ell^(ν-1))-(ν-1)*log₂ (ell/H))) := by
      rw [Real.exp_add,Real.exp_log hH]
      rfl
    _ = Real.exp (Real.log Λ+Real.log H*ν) := by
      congr 1
      unfold log₂
      rw [Real.log_mul hΛ.ne' (Real.rpow_pos_of_pos hell (ν-1)).ne',
        Real.rpow_def_of_pos hell,Real.log_exp,Real.log_div hell.ne' hH.ne']
      field_simp [log_two_pos.ne']
      ring
    _ = Λ*H^ν := by
      rw [Real.exp_add,Real.exp_log hΛ,Real.rpow_def_of_pos hH]

/-- Squared source energy is converted to a norm estimate only after
paying twice the desired norm decay in the exponent. -/
theorem norm_decay_of_squared_energy {x K ell delta beta t q : ℝ} (e n : ℕ)
    (hx : 0 ≤ x) (hK : 0 ≤ K) (hell : 0 < ell) (hbeta : 0 < beta)
    (hdelta : delta = ell*exp₂ (-(t+q)))
    (henergy : x^2 ≤ K*delta^e*beta^n)
    (hgate : (max (log₂ beta) 0+2)*(n : ℝ) ≤ (e : ℝ)*(t+q)) :
    x ≤ Real.sqrt (K*ell^e)*(1/2 : ℝ)^n := by
  have hbeta_id : beta^n = exp₂ (log₂ beta*(n : ℝ)) := by
    rw [mul_comm,exp₂_nat_mul,exp₂_log₂ hbeta]
  have hidentity : delta^e*beta^n =
      ell^e*exp₂ (-(e : ℝ)*(t+q)+log₂ beta*(n : ℝ)) := by
    calc
      delta^e*beta^n = ell^e*
          (exp₂ ((e : ℝ)*(-(t+q)))*exp₂ (log₂ beta*(n : ℝ))) := by
        rw [hdelta,mul_pow,hbeta_id,← exp₂_nat_mul]
        ring
      _ = ell^e*exp₂ (-(e : ℝ)*(t+q)+log₂ beta*(n : ℝ)) := by
        rw [← exp₂_add]
        congr 2
        ring
  have hb := mul_le_mul_of_nonneg_right (le_max_left (log₂ beta) 0)
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hexponent : -(e : ℝ)*(t+q)+log₂ beta*(n : ℝ) ≤ -2*(n : ℝ) := by
    nlinarith
  have hbound : x^2 ≤ (K*ell^e)*exp₂ (-2*(n : ℝ)) := by
    calc
      x^2 ≤ K*(delta^e*beta^n) := by simpa only [mul_assoc] using henergy
      _ = (K*ell^e)*exp₂ (-(e : ℝ)*(t+q)+log₂ beta*(n : ℝ)) := by
        rw [hidentity,mul_assoc]
      _ ≤ (K*ell^e)*exp₂ (-2*(n : ℝ)) :=
        mul_le_mul_of_nonneg_left (exp₂_mono hexponent)
          (mul_nonneg hK (pow_nonneg hell.le _))
  have hKell : 0 ≤ K*ell^e := mul_nonneg hK (pow_nonneg hell.le _)
  have hsq : (Real.sqrt (K*ell^e)*exp₂ (-(n : ℝ)))^2 =
      (K*ell^e)*exp₂ (-2*(n : ℝ)) := by
    rw [mul_pow,Real.sq_sqrt hKell,← exp₂_nat_mul]
    congr 2
    norm_num <;> ring
  have hnonneg : 0 ≤ Real.sqrt (K*ell^e)*exp₂ (-(n : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (exp₂_pos _).le
  rw [← hsq] at hbound
  have hnorm : x ≤ Real.sqrt (K*ell^e)*exp₂ (-(n : ℝ)) := by nlinarith
  simpa only [exp₂_neg_nat] using hnorm

def insertionLoss (s q A b : ℝ) (n : ℕ) : ℝ := max s (q+A+b*n)
def asymmetricMargin (theta s q A : ℝ) : ℝ := min (theta-s) (theta-q-A)/2
def asymmetricDepth (theta s q A b : ℝ) : ℕ :=
  ⌊(theta-q-A-asymmetricMargin theta s q A)/b⌋₊
def cappedAsymmetricDepth (theta s q A b P : ℝ) : ℕ :=
  ⌊min ((theta-q-A-asymmetricMargin theta s q A)/b) P⌋₊

theorem asymmetric_margin_nonneg {theta s q A : ℝ}
    (hs : s ≤ theta) (hq : q+A ≤ theta) :
    0 ≤ asymmetricMargin theta s q A := by
  unfold asymmetricMargin
  exact div_nonneg (le_min (by linarith) (by linarith)) (by norm_num)

theorem asymmetric_margin_le_old {theta s q A : ℝ}
    (hs : s ≤ theta) (hq : q+A ≤ theta) :
    asymmetricMargin theta s q A ≤ theta-s := by
  have hmin := min_le_left (theta-s) (theta-q-A)
  unfold asymmetricMargin
  linarith

theorem asymmetric_margin_le_host_half (theta s q A : ℝ) :
    asymmetricMargin theta s q A ≤ (theta-q-A)/2 := by
  exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

theorem asymmetric_floor_budget {theta s q A b : ℝ}
    (hb : 0 < b) (hs : s ≤ theta) (hq : q+A ≤ theta) :
    insertionLoss s q A b (asymmetricDepth theta s q A b) ≤
      theta-asymmetricMargin theta s q A := by
  have hm := asymmetric_margin_le_host_half theta s q A
  have harg : 0 ≤ (theta-q-A-asymmetricMargin theta s q A)/b := by
    apply div_nonneg _ hb.le
    linarith
  have hfloor := Nat.floor_le harg
  have hcost : b*(asymmetricDepth theta s q A b : ℝ) ≤
      theta-q-A-asymmetricMargin theta s q A := by
    simpa [asymmetricDepth,mul_comm] using (le_div_iff₀ hb).mp hfloor
  unfold insertionLoss
  exact max_le (by linarith [asymmetric_margin_le_old hs hq]) (by linarith)

theorem capped_asymmetric_floor_budget {theta s q A b P : ℝ}
    (hb : 0 < b) (hs : s ≤ theta) (hq : q+A ≤ theta) (hP : 0 ≤ P) :
    insertionLoss s q A b (cappedAsymmetricDepth theta s q A b P) ≤
      theta-asymmetricMargin theta s q A ∧
    (cappedAsymmetricDepth theta s q A b P : ℝ) ≤ P := by
  have hm := asymmetric_margin_le_host_half theta s q A
  have harg : 0 ≤ (theta-q-A-asymmetricMargin theta s q A)/b := by
    apply div_nonneg _ hb.le
    linarith
  have hf := Nat.floor_le (le_min harg hP)
  have hleft := hf.trans (min_le_left _ _)
  have hright := hf.trans (min_le_right _ _)
  have hcost : b*(cappedAsymmetricDepth theta s q A b P : ℝ) ≤
      theta-q-A-asymmetricMargin theta s q A := by
    simpa [cappedAsymmetricDepth,mul_comm] using (le_div_iff₀ hb).mp hleft
  refine ⟨?_,by simpa [cappedAsymmetricDepth] using hright⟩
  exact max_le (by linarith [asymmetric_margin_le_old hs hq]) (by linarith)

theorem tail_cofinal (N : ℕ) : Tendsto (fun j : ℕ => N+j) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  exact eventually_atTop.2 ⟨a,by intro j hj; omega⟩

theorem linear_minus_sublinear_tendsto {t r : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hr : Tendsto (fun i => r i/t i) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) : Tendsto (fun i => a*t i-r i) atTop atTop := by
  have hh : 0 < a/2 := half_pos ha
  apply tendsto_atTop_mono' atTop _ (ht.const_mul_atTop hh)
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hr.eventually (gt_mem_nhds hh)]
    with i hti hri
  have hsmall := (div_lt_iff₀ hti).mp hri
  linarith

/-- A scalar weak-log estimate gives every logarithmic power on the same
sequence. The input has already been normalized in the physical producer. -/
theorem all_log_powers_of_weak_log {n : ℕ → ℕ} {L output : ℕ → ℝ}
    {c gamma : ℝ} (hc : 0 < c) (hgamma : 1 < gamma)
    (hn : Tendsto n atTop atTop) (hL : ∀ i, 1 ≤ L i)
    (hweak : Tendsto (fun i => Real.log (L i)/(n i : ℝ)) atTop (𝓝 0))
    (hgrowth : ∀ i, c*gamma^(n i) ≤ output i) :
    ∀ p : ℝ, 0 ≤ p → Tendsto (fun i => output i/(L i)^p) atTop atTop := by
  intro p hp
  let a := Real.log gamma/2
  have ha : 0 < a := half_pos (Real.log_pos hgamma)
  have hnreal : Tendsto (fun i => (n i : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hbase := (Real.tendsto_exp_atTop.comp (hnreal.const_mul_atTop ha)).const_mul_atTop hc
  apply tendsto_atTop_mono' atTop _ hbase
  have htol : 0 < a/(p+1) := div_pos ha (by linarith)
  filter_upwards [hn.eventually (eventually_ge_atTop (1 : ℕ)),
    hweak.eventually (gt_mem_nhds htol)] with i hni hsmall
  have hnpos : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i by omega)
  have hLi : 0 < L i := lt_of_lt_of_le zero_lt_one (hL i)
  have hlog : 0 ≤ Real.log (L i) := Real.log_nonneg (hL i)
  have hlogsmall := (div_lt_iff₀ hnpos).mp hsmall
  have hmul := mul_le_mul_of_nonneg_right hlogsmall.le (show 0 ≤ p+1 by linarith)
  have hcancel : (a/(p+1)*(n i : ℝ))*(p+1) = a*(n i : ℝ) := by
    have hp1 : p+1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hp1]
  rw [hcancel] at hmul
  have hexponent : a*(n i : ℝ) ≤ (n i : ℝ)*Real.log gamma-p*Real.log (L i) := by
    dsimp [a] at *
    nlinarith
  calc
    c*Real.exp (a*(n i : ℝ)) ≤
        c*Real.exp ((n i : ℝ)*Real.log gamma-p*Real.log (L i)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hc.le
    _ = c*gamma^(n i)/(L i)^p := by
      rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log (lt_trans zero_lt_one hgamma),
        Real.rpow_def_of_pos hLi]
      rw [mul_comm p (Real.log (L i))]
      ring
    _ ≤ output i/(L i)^p :=
      div_le_div_of_nonneg_right (hgrowth i) (Real.rpow_nonneg hLi.le p)

/-- A clock only chooses actual available labels start+j and integer
depths. It contains no mesh, source, operator, or instability conclusion. -/
structure Clock (t s q : ℕ → ℝ) (A b : ℝ) where
  start : ℕ
  depth : ℕ → ℕ
  positive : ∀ j, 1 ≤ depth j
  time_nonneg : ∀ j, 0 ≤ t (start+j)
  cofinalDepth : Tendsto depth atTop atTop

namespace Clock
variable {t s q : ℕ → ℝ} {A b : ℝ}
def loss (C : Clock t s q A b) (j : ℕ) : ℝ :=
  insertionLoss (s (C.start+j)) (q (C.start+j)) A b (C.depth j)
def envelope (C : Clock t s q A b) (j : ℕ) : ℝ :=
  1+Real.log 2*(t (C.start+j)+C.loss j)
def WeakLog (C : Clock t s q A b) : Prop :=
  Tendsto (fun j => Real.log (C.envelope j)/(C.depth j : ℝ)) atTop (𝓝 0)
def SublinearLoss (C : Clock t s q A b) : Prop :=
  Tendsto (fun j => C.loss j/t (C.start+j)) atTop (𝓝 0)
def EnergyGate (C : Clock t s q A b) (e beta : ℝ) : Prop :=
  ∀ j, (max (log₂ beta) 0+2)*(C.depth j : ℝ) ≤ e*(t (C.start+j)+q (C.start+j))
end Clock

structure AsymmetricPremises (t s q theta : ℕ → ℝ) (A : ℝ) : Prop where
  cofinal : Tendsto t atTop atTop
  old_nonneg : ∀ i, 0 ≤ s i
  host_nonneg : ∀ i, 0 ≤ q i
  sublinear : Tendsto (fun i => theta i/t i) atTop (𝓝 0)
  old_margin : Tendsto (fun i => theta i-s i) atTop atTop
  host_margin : Tendsto (fun i => (theta i-q i-A)/Real.log (2+t i)) atTop atTop

def AsymmetricClockConclusion {t s q theta : ℕ → ℝ} {A b : ℝ}
    (C : Clock t s q A b) (e beta : ℝ) : Prop :=
  (∀ j, C.loss j ≤ theta (C.start+j)-
    asymmetricMargin (theta (C.start+j)) (s (C.start+j)) (q (C.start+j)) A) ∧
  Tendsto (fun j => asymmetricMargin (theta (C.start+j))
    (s (C.start+j)) (q (C.start+j)) A) atTop atTop ∧
  C.SublinearLoss ∧ C.WeakLog ∧ (0 < e → C.EnergyGate e beta)

private theorem clock_log_tendsto {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => Real.log (2+t i)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun i => by linarith) ht)

private theorem dominates_clock_log {t x : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hx : Tendsto (fun i => x i/Real.log (2+t i)) atTop atTop) :
    Tendsto x atTop atTop := by
  have hlog := clock_log_tendsto ht
  apply tendsto_atTop_mono' atTop _ hlog
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),
    hx.eventually (eventually_ge_atTop 1)] with i hLi hxi
  have hLpos : 0 < Real.log (2+t i) := by linarith
  simpa only [one_mul] using (le_div_iff₀ hLpos).mp hxi

private theorem asymmetric_feasible {t s q theta : ℕ → ℝ} {A : ℝ}
    (h : AsymmetricPremises t s q theta A) :
    ∀ᶠ i in atTop, s i ≤ theta i ∧ q i+A ≤ theta i := by
  have hu := dominates_clock_log h.cofinal h.host_margin
  filter_upwards [h.old_margin.eventually (eventually_ge_atTop 0),
    hu.eventually (eventually_ge_atTop 0)] with i hsi hqi
  constructor <;> linarith

private theorem asymmetric_margin_tendsto {t s q theta : ℕ → ℝ} {A : ℝ}
    (h : AsymmetricPremises t s q theta A) :
    Tendsto (fun i => asymmetricMargin (theta i) (s i) (q i) A) atTop atTop := by
  have hu := dominates_clock_log h.cofinal h.host_margin
  have hmin : Tendsto (fun i => min (theta i-s i) (theta i-q i-A)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [h.old_margin.eventually (eventually_ge_atTop B),
      hu.eventually (eventually_ge_atTop B)] with i hsi hqi
    exact le_min hsi hqi
  simpa only [asymmetricMargin, div_eq_mul_inv, one_mul, mul_comm] using
    hmin.const_mul_atTop (by norm_num : (0 : ℝ) < 1/2)

/-- The floor keeps a logarithmically large depth and the original
sublinear upper budget. This is a scalar statement about the actual
argument of the natural floor, independent of mesh enumeration speed. -/
private theorem floor_clock_limits {t x theta : ℕ → ℝ} {b : ℝ}
    (ht : Tendsto t atTop atTop) (hb : 0 < b)
    (htheta : Tendsto (fun i => theta i/t i) atTop (𝓝 0))
    (hxlog : Tendsto (fun i => x i/Real.log (2+t i)) atTop atTop)
    (hupper : ∀ᶠ i in atTop, x i ≤ theta i/b) :
    Tendsto (fun i => ⌊x i⌋₊) atTop atTop ∧
    Tendsto (fun i => (⌊x i⌋₊ : ℝ)/t i) atTop (𝓝 0) ∧
    Tendsto (fun i => Real.log (2+t i)/(⌊x i⌋₊ : ℝ)) atTop (𝓝 0) := by
  have hx := dominates_clock_log ht hxlog
  have hn : Tendsto (fun i => ⌊x i⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hx
  refine ⟨hn, ?_, ?_⟩
  · have hlim : Tendsto (fun i => (theta i/t i)/b) atTop (𝓝 0) := by
      simpa only [zero_div] using htheta.div_const b
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hti
      exact div_nonneg (Nat.cast_nonneg _) hti.le
    · filter_upwards [ht.eventually (eventually_gt_atTop 0),
        hx.eventually (eventually_ge_atTop 0), hupper] with i hti hxi hui
      calc
        (⌊x i⌋₊ : ℝ)/t i ≤ (theta i/b)/t i :=
          div_le_div_of_nonneg_right ((Nat.floor_le hxi).trans hui) hti.le
        _ = (theta i/t i)/b := by ring
  · have hinv : Tendsto (fun i => Real.log (2+t i)/x i) atTop (𝓝 0) := by
      simpa only [Function.comp_def,inv_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hxlog
    have hlim : Tendsto (fun i => 2*(Real.log (2+t i)/x i)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [(clock_log_tendsto ht).eventually (eventually_ge_atTop 0)] with i hLi
      exact div_nonneg hLi (Nat.cast_nonneg _)
    · filter_upwards [hx.eventually (eventually_ge_atTop 2),
        (clock_log_tendsto ht).eventually (eventually_ge_atTop 0)] with i hxi hLi
      have hxpos : 0 < x i := by linarith
      have hhalf : x i/2 ≤ (⌊x i⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (x i)]
      calc
        Real.log (2+t i)/(⌊x i⌋₊ : ℝ) ≤ Real.log (2+t i)/(x i/2) :=
          div_le_div_of_nonneg_left hLi (half_pos hxpos) hhalf
        _ = 2*(Real.log (2+t i)/x i) := by field_simp [hxpos.ne']

private theorem clock_envelope_log_bounds {t loss : ℝ}
    (ht : 0 ≤ t) (hl : 0 ≤ loss) (hlt : loss ≤ t) :
    0 ≤ Real.log (1+Real.log 2*(t+loss)) ∧
    Real.log (1+Real.log 2*(t+loss)) ≤ 2*Real.log (2+t) := by
  have hbase : 1 ≤ 1+Real.log 2*(t+loss) := by
    linarith [mul_nonneg log_two_pos.le (add_nonneg ht hl)]
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hb : 1+Real.log 2*(t+loss) ≤ (2+t)^2 := by
    have h1 := mul_le_mul_of_nonneg_left (show t+loss ≤ 2*t by linarith) log_two_pos.le
    have h2 := mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ 2*t by linarith)
    nlinarith [sq_nonneg t]
  refine ⟨Real.log_nonneg hbase, ?_⟩
  simpa only [Real.log_pow, Nat.cast_ofNat] using
    Real.log_le_log (lt_of_lt_of_le zero_lt_one hbase) hb

/-- Choose a tail only after all scalar budgets are proved. The cutoff
argument lets a caller retain another independently established scalar
cap without adding a final-output predicate to the construction. -/
private theorem asymmetric_clock_of_depth {t s q theta : ℕ → ℝ} {A b : ℝ}
    (h : AsymmetricPremises t s q theta A) (n : ℕ → ℕ) (e beta : ℝ)
    (hn : Tendsto n atTop atTop)
    (hnt : Tendsto (fun i => (n i : ℝ)/t i) atTop (𝓝 0))
    (hnlog : Tendsto (fun i => Real.log (2+t i)/(n i : ℝ)) atTop (𝓝 0))
    (hbudget : ∀ᶠ i in atTop, insertionLoss (s i) (q i) A b (n i) ≤
      theta i-asymmetricMargin (theta i) (s i) (q i) A) (cutoff : ℕ) :
    ∃ C : Clock t s q A b, cutoff ≤ C.start ∧
      (∀ j, C.depth j = n (C.start+j)) ∧
      AsymmetricClockConclusion (theta := theta) C e beta := by
  let R (i : ℕ) := insertionLoss (s i) (q i) A b (n i)
  have hR (i : ℕ) : 0 ≤ R i := (h.old_nonneg i).trans (le_max_left _ _)
  have hm := asymmetric_margin_tendsto h
  have hRt : Tendsto (fun i => R i/t i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.sublinear ?_ ?_
    · filter_upwards [h.cofinal.eventually (eventually_gt_atTop 0)] with i hti
      exact div_nonneg (hR i) hti.le
    · filter_upwards [h.cofinal.eventually (eventually_gt_atTop 0),
        hm.eventually (eventually_ge_atTop 0), hbudget] with i hti hmi hbi
      exact div_le_div_of_nonneg_right (by dsimp [R]; linarith) hti.le
  have hweak : Tendsto (fun i => Real.log (1+Real.log 2*(t i+R i))/(n i : ℝ))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => 2*(Real.log (2+t i)/(n i : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hnlog.const_mul 2
    have hbounds : ∀ᶠ i in atTop,
        0 ≤ Real.log (1+Real.log 2*(t i+R i)) ∧
        Real.log (1+Real.log 2*(t i+R i)) ≤ 2*Real.log (2+t i) := by
      filter_upwards [h.cofinal.eventually (eventually_gt_atTop 0),
        h.sublinear.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        hm.eventually (eventually_ge_atTop 0), hbudget] with i hti hthetai hmi hbi
      have htheta_le : theta i ≤ t i := by
        have hh := (div_lt_iff₀ hti).mp hthetai
        linarith
      exact clock_envelope_log_bounds hti.le (hR i) (by dsimp [R]; linarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hbounds] with i hi
      exact div_nonneg hi.1 (Nat.cast_nonneg _)
    · filter_upwards [hbounds] with i hi
      simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right hi.2 (Nat.cast_nonneg (n i) : (0 : ℝ) ≤ n i)
  let D := max (log₂ beta) 0+2
  have hgate : ∀ᶠ i in atTop, 0 < e →
      D*(n i : ℝ) ≤ e*(t i+q i) := by
    by_cases hepos : 0 < e
    · have hlim : Tendsto (fun i => D*((n i : ℝ)/t i)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hnt.const_mul D
      filter_upwards [h.cofinal.eventually (eventually_gt_atTop 0),
        hlim.eventually (gt_mem_nhds hepos)] with i hti hsmall
      intro hei
      have hdiv : D*(n i : ℝ)/t i < e := by simpa only [mul_div_assoc] using hsmall
      have hmul := (div_lt_iff₀ hti).mp hdiv
      nlinarith [mul_nonneg hei.le (h.host_nonneg i)]
    · exact Eventually.of_forall (fun _ hei => (hepos hei).elim)
  have hgood : ∀ᶠ i in atTop, 1 ≤ n i ∧ 0 ≤ t i ∧
      R i ≤ theta i-asymmetricMargin (theta i) (s i) (q i) A ∧
      (0 < e → D*(n i : ℝ) ≤ e*(t i+q i)) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1),
      h.cofinal.eventually (eventually_ge_atTop 0), hbudget, hgate] with i hni hti hbi hgi
    exact ⟨hni, hti, hbi, hgi⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  let start := max cutoff N
  have hchosen (j : ℕ) := hN (start+j) (by dsimp [start]; omega)
  let C : Clock t s q A b :=
    { start := start
      depth := fun j => n (start+j)
      positive := fun j => (hchosen j).1
      time_nonneg := fun j => (hchosen j).2.1
      cofinalDepth := hn.comp (tail_cofinal start) }
  refine ⟨C, le_max_left _ _, (fun _ => rfl), ?_⟩
  refine ⟨(fun j => (hchosen j).2.2.1), hm.comp (tail_cofinal start), ?_, ?_, ?_⟩
  · exact hRt.comp (tail_cofinal start)
  · exact hweak.comp (tail_cofinal start)
  · intro hei j
    exact (hchosen j).2.2.2 hei

private theorem asymmetric_argument_bounds {t s q theta : ℕ → ℝ} {A b : ℝ}
    (hA : 0 ≤ A) (hb : 0 < b) (h : AsymmetricPremises t s q theta A) :
    Tendsto (fun i => ((theta i-q i-A-asymmetricMargin (theta i) (s i) (q i) A)/b)/
      Real.log (2+t i)) atTop atTop ∧
    ∀ᶠ i in atTop,
      (theta i-q i-A-asymmetricMargin (theta i) (s i) (q i) A)/b ≤ theta i/b := by
  constructor
  · have hc : 0 < (1/2 : ℝ)/b := div_pos (by norm_num) hb
    apply tendsto_atTop_mono' atTop _ (h.host_margin.const_mul_atTop hc)
    filter_upwards [(clock_log_tendsto h.cofinal).eventually (eventually_ge_atTop 0)]
      with i hLi
    have hm := asymmetric_margin_le_host_half (theta i) (s i) (q i) A
    calc
      ((1/2 : ℝ)/b)*((theta i-q i-A)/Real.log (2+t i)) =
          ((theta i-q i-A)/2/b)/Real.log (2+t i) := by ring
      _ ≤ ((theta i-q i-A-asymmetricMargin (theta i) (s i) (q i) A)/b)/
          Real.log (2+t i) :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hb.le) hLi
  · filter_upwards [asymmetric_feasible h] with i hi
    have hm := asymmetric_margin_nonneg hi.1 hi.2
    exact div_le_div_of_nonneg_right (by linarith [h.host_nonneg i]) hb.le

theorem asymmetric_clock (t s q theta : ℕ → ℝ) (A b e beta : ℝ)
    (hA : 0 ≤ A) (hb : 0 < b) (he : 0 ≤ e) (hbeta : 0 < beta)
    (h : AsymmetricPremises t s q theta A) :
    ∃ C : Clock t s q A b,
      (∀ j, C.depth j = asymmetricDepth (theta (C.start+j))
        (s (C.start+j)) (q (C.start+j)) A b) ∧
      AsymmetricClockConclusion (theta := theta) C e beta := by
  obtain ⟨hxlog, hupper⟩ := asymmetric_argument_bounds hA hb h
  obtain ⟨hn, hnt, hnlog⟩ := floor_clock_limits h.cofinal hb h.sublinear hxlog hupper
  have hbudget : ∀ᶠ i in atTop,
      insertionLoss (s i) (q i) A b (asymmetricDepth (theta i) (s i) (q i) A b) ≤
        theta i-asymmetricMargin (theta i) (s i) (q i) A := by
    filter_upwards [asymmetric_feasible h] with i hi
    exact asymmetric_floor_budget hb hi.1 hi.2
  obtain ⟨C, hstart, hdepth, hconclusion⟩ := asymmetric_clock_of_depth h
    (fun i => asymmetricDepth (theta i) (s i) (q i) A b) e beta hn hnt hnlog hbudget 0
  exact ⟨C, hdepth, hconclusion⟩

theorem asymmetric_clock_capped (t s q theta P : ℕ → ℝ) (A b e beta : ℝ)
    (hA : 0 ≤ A) (hb : 0 < b) (he : 0 ≤ e) (hbeta : 0 < beta)
    (h : AsymmetricPremises t s q theta A)
    (hP : Tendsto (fun i => min (theta i-q i-A) (P i)/Real.log (2+t i)) atTop atTop) :
    ∃ C : Clock t s q A b,
      (∀ j, C.depth j = cappedAsymmetricDepth (theta (C.start+j))
        (s (C.start+j)) (q (C.start+j)) A b (P (C.start+j))) ∧
      (∀ j, (C.depth j : ℝ) ≤ P (C.start+j)) ∧
      AsymmetricClockConclusion (theta := theta) C e beta := by
  obtain ⟨hzlog, hzupper⟩ := asymmetric_argument_bounds hA hb h
  let z (i : ℕ) := (theta i-q i-A-asymmetricMargin (theta i) (s i) (q i) A)/b
  have hxlog : Tendsto (fun i => min (z i) (P i)/Real.log (2+t i)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [hzlog.eventually (eventually_ge_atTop B),
      hP.eventually (eventually_ge_atTop B),
      (clock_log_tendsto h.cofinal).eventually (eventually_gt_atTop 0)]
      with i hzi hPi hLi
    apply (le_div_iff₀ hLi).mpr
    exact le_min ((le_div_iff₀ hLi).mp hzi)
      (((le_div_iff₀ hLi).mp hPi).trans (min_le_right _ _))
  have hupper : ∀ᶠ i in atTop, min (z i) (P i) ≤ theta i/b := by
    filter_upwards [hzupper] with i hi
    exact (min_le_left _ _).trans hi
  obtain ⟨hn, hnt, hnlog⟩ := floor_clock_limits h.cofinal hb h.sublinear hxlog hupper
  have hPnonneg : ∀ᶠ i in atTop, 0 ≤ P i := by
    filter_upwards [hP.eventually (eventually_ge_atTop 0),
      (clock_log_tendsto h.cofinal).eventually (eventually_gt_atTop 0)] with i hi hLi
    have hmin : 0 ≤ min (theta i-q i-A) (P i) := by
      simpa only [zero_mul] using (le_div_iff₀ hLi).mp hi
    exact hmin.trans (min_le_right _ _)
  have hbudgets : ∀ᶠ i in atTop,
      insertionLoss (s i) (q i) A b (cappedAsymmetricDepth (theta i) (s i) (q i) A b (P i)) ≤
        theta i-asymmetricMargin (theta i) (s i) (q i) A ∧
      (cappedAsymmetricDepth (theta i) (s i) (q i) A b (P i) : ℝ) ≤ P i := by
    filter_upwards [asymmetric_feasible h, hPnonneg] with i hi hPi
    exact capped_asymmetric_floor_budget hb hi.1 hi.2 hPi
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbudgets.mono (fun _ hi => hi.2))
  obtain ⟨C, hstart, hdepth, hconclusion⟩ := asymmetric_clock_of_depth h
    (fun i => cappedAsymmetricDepth (theta i) (s i) (q i) A b (P i)) e beta
    hn hnt hnlog (hbudgets.mono (fun _ hi => hi.1)) N
  refine ⟨C, hdepth, ?_, hconclusion⟩
  intro j
  rw [hdepth j]
  exact hN (C.start+j) (by omega)

def fixedMargin (t q : ℝ) (ν chi A : ℝ) : ℝ := (ν-1)*t-q-chi-A
def energySlope (e beta : ℝ) : ℝ := e/(max (log₂ beta) 0+2)
def fixedDepth (u b : ℝ) : ℕ := ⌊u/b⌋₊
def energyCappedDepth (u b e beta t : ℝ) : ℕ :=
  ⌊min (u/b) (energySlope e beta*t)⌋₊

theorem fixed_floor_budget {u b : ℝ} (hu : 0 ≤ u) (hb : 0 < b) :
    b*(fixedDepth u b : ℝ) ≤ u := by
  have hf := Nat.floor_le (div_nonneg hu hb.le)
  simpa [fixedDepth,mul_comm] using (le_div_iff₀ hb).mp hf

/-- The logarithm is negligible on the actual available time scale.
The proof composes Mathlib's exponential/power asymptotic with log(2+t),
so it makes no assumption on enumeration speed. -/
private theorem time_div_clock_log {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => t i/Real.log (2+t i)) atTop atTop := by
  have hL := clock_log_tendsto ht
  have hbase : Tendsto (fun i => (2+t i)/Real.log (2+t i)) atTop atTop := by
    apply ((tendsto_exp_div_rpow_atTop 1).comp hL).congr'
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with i hi
    dsimp only [Function.comp_apply]
    rw [Real.rpow_one,Real.exp_log (by linarith : 0 < 2+t i)]
  apply tendsto_atTop_mono' atTop _
    (hbase.const_mul_atTop (by norm_num : (0 : ℝ) < 1/2))
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    hL.eventually (eventually_gt_atTop 0)] with i hi hLi
  calc
    (1/2 : ℝ)*((2+t i)/Real.log (2+t i)) =
        ((2+t i)/2)/Real.log (2+t i) := by ring
    _ ≤ t i/Real.log (2+t i) := div_le_div_of_nonneg_right (by linarith) hLi.le

private theorem clock_log_div_time {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => Real.log (2+t i)/t i) atTop (𝓝 0) := by
  simpa only [Function.comp_def,inv_div] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (time_div_clock_log ht)

private theorem floor_log_limits {t x : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hxlog : Tendsto (fun i => x i/Real.log (2+t i)) atTop atTop) :
    Tendsto (fun i => ⌊x i⌋₊) atTop atTop ∧
    Tendsto (fun i => Real.log (2+t i)/(⌊x i⌋₊ : ℝ)) atTop (𝓝 0) := by
  have hx := dominates_clock_log ht hxlog
  refine ⟨tendsto_nat_floor_atTop.comp hx,?_⟩
  have hinv : Tendsto (fun i => Real.log (2+t i)/x i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hxlog
  have hlim : Tendsto (fun i => 2*(Real.log (2+t i)/x i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [(clock_log_tendsto ht).eventually (eventually_ge_atTop 0)] with i hi
    exact div_nonneg hi (Nat.cast_nonneg _)
  · filter_upwards [hx.eventually (eventually_ge_atTop 2),
      (clock_log_tendsto ht).eventually (eventually_ge_atTop 0)] with i hi hLi
    have hp : 0 < x i := by linarith
    have hhalf : x i/2 ≤ (⌊x i⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x i)]
    calc
      _ ≤ Real.log (2+t i)/(x i/2) := div_le_div_of_nonneg_left hLi (half_pos hp) hhalf
      _ = _ := by field_simp [hp.ne']

private theorem weak_log_of_linear_loss {t R : ℕ → ℝ} {n : ℕ → ℕ}
    (ht : Tendsto t atTop atTop) (hR : ∀ i, 0 ≤ R i)
    (hnlog : Tendsto (fun i => Real.log (2+t i)/(n i : ℝ)) atTop (𝓝 0))
    (B : ℝ) (hB : 0 ≤ B) (hupper : ∀ᶠ i in atTop, R i ≤ B*t i) :
    Tendsto (fun i => Real.log (1+Real.log 2*(t i+R i))/(n i : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => 2*(Real.log (2+t i)/(n i : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hnlog.const_mul 2
  have hbounds : ∀ᶠ i in atTop,
      0 ≤ Real.log (1+Real.log 2*(t i+R i)) ∧
      Real.log (1+Real.log 2*(t i+R i)) ≤ 2*Real.log (2+t i) := by
    filter_upwards [ht.eventually (eventually_ge_atTop (max 0 B)),hupper] with i hti hi
    have ht0 := (le_max_left 0 B).trans hti
    have hBt := (le_max_right 0 B).trans hti
    have hbase : 1 ≤ 1+Real.log 2*(t i+R i) := by
      linarith [mul_nonneg log_two_pos.le (add_nonneg ht0 (hR i))]
    have hl2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh
      exact hh
    have hprod := mul_le_mul_of_nonneg_right hl2 (add_nonneg ht0 (hR i))
    have hsq := mul_le_mul_of_nonneg_right hBt ht0
    have hpoly : 1+Real.log 2*(t i+R i) ≤ (2+t i)^2 := by nlinarith
    refine ⟨Real.log_nonneg hbase,?_⟩
    simpa only [Real.log_pow,Nat.cast_ofNat] using
      Real.log_le_log (lt_of_lt_of_le zero_lt_one hbase) hpoly
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hbounds] with i hi
    exact div_nonneg hi.1 (Nat.cast_nonneg _)
  · filter_upwards [hbounds] with i hi
    simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right hi.2 (Nat.cast_nonneg (n i) : (0 : ℝ) ≤ n i)

private theorem energySlope_pos {e beta : ℝ} (he : 0 < e) : 0 < energySlope e beta := by
  apply div_pos he
  linarith [le_max_right (log₂ beta) 0]

private theorem exp₂_log₂_nat {gamma : ℝ} (hg : 0 < gamma) (n : ℕ) :
    exp₂ (log₂ gamma*(n : ℝ))=gamma^n := by
  rw [mul_comm,exp₂_nat_mul,exp₂_log₂ hg]

theorem fixed_grading_clock (t s q : ℕ → ℝ) (A b e beta ν chi : ℝ)
    (hA : 0 ≤ A) (hb : 0 < b) (hbeta : 0 < beta) (hν : 1 < ν)
    (ht : Tendsto t atTop atTop) (hs : ∀ i, 0 ≤ s i) (hq : ∀ i, 0 ≤ q i)
    (hold : ∀ᶠ i in atTop, s i ≤ (ν-1)*t i-chi)
    (hu : Tendsto (fun i => fixedMargin (t i) (q i) ν chi A/Real.log (2+t i)) atTop atTop)
    (cap : Bool) (hcap : cap = true → 0 < e) :
    ∃ C : Clock t s q A b,
      (∀ j, C.depth j = if cap then
        energyCappedDepth (fixedMargin (t (C.start+j)) (q (C.start+j)) ν chi A)
          b e beta (t (C.start+j)) else
        fixedDepth (fixedMargin (t (C.start+j)) (q (C.start+j)) ν chi A) b) ∧
      (∀ j, C.loss j ≤ (ν-1)*t (C.start+j)-chi) ∧ C.WeakLog ∧
      (cap = true → C.EnergyGate e beta) ∧
      (∀ gamma : ℝ, 1 < gamma → (∀ i, q i = 0) →
        if cap then ∀ eta : ℝ, 0 < eta →
          eta < min ((ν-1)/b) (energySlope e beta)*log₂ gamma →
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
            c*exp₂ (eta*t (C.start+j)) ≤ gamma^(C.depth j)
        else ∃ c : ℝ, 0 < c ∧ ∀ j,
          c*exp₂ (((ν-1)*log₂ gamma/b)*t (C.start+j)) ≤ gamma^(C.depth j)) := by
  let u (i : ℕ) := fixedMargin (t i) (q i) ν chi A
  let z (i : ℕ) := if cap then min (u i/b) (energySlope e beta*t i) else u i/b
  let n (i : ℕ) := ⌊z i⌋₊
  have hulog : Tendsto (fun i => (u i/b)/Real.log (2+t i)) atTop atTop := by
    simpa only [u,div_eq_mul_inv,mul_assoc,mul_left_comm] using
      hu.const_mul_atTop (inv_pos.mpr hb)
  have hzlog : Tendsto (fun i => z i/Real.log (2+t i)) atTop atTop := by
    cases hc : cap with
    | false => simpa [z,hc] using hulog
    | true =>
      have hepos := hcap hc
      have hE : Tendsto (fun i => energySlope e beta*t i/Real.log (2+t i)) atTop atTop := by
        simpa only [mul_div_assoc] using
          (time_div_clock_log ht).const_mul_atTop (energySlope_pos hepos)
      apply tendsto_atTop.2
      intro M
      filter_upwards [hulog.eventually (eventually_ge_atTop M),
        hE.eventually (eventually_ge_atTop M),
        (clock_log_tendsto ht).eventually (eventually_gt_atTop 0)] with i hui hEi hLi
      simpa [z,hc] using (le_div_iff₀ hLi).mpr
        (le_min ((le_div_iff₀ hLi).mp hui) ((le_div_iff₀ hLi).mp hEi))
  have hz := dominates_clock_log ht hzlog
  obtain ⟨hn,hnlog⟩ := floor_log_limits ht hzlog
  have hbudget : ∀ᶠ i in atTop,
      insertionLoss (s i) (q i) A b (n i) ≤ (ν-1)*t i-chi ∧
      (cap=true → (max (log₂ beta) 0+2)*(n i : ℝ) ≤ e*(t i+q i)) := by
    filter_upwards [hold,hz.eventually (eventually_ge_atTop 0),
      ht.eventually (eventually_ge_atTop 0)] with i holdi hzi hti
    have hf : (n i : ℝ) ≤ z i := Nat.floor_le hzi
    have hzu : z i ≤ u i/b := by cases cap <;> simp [z,min_le_left]
    have hcost := (le_div_iff₀ hb).mp (hf.trans hzu)
    constructor
    · apply max_le holdi
      dsimp only [u,fixedMargin] at hcost
      nlinarith
    · intro hc
      have hepos := hcap hc
      have hE : (n i : ℝ) ≤ energySlope e beta*t i := by
        exact hf.trans (by simpa [z,hc] using
          (min_le_right (u i/b) (energySlope e beta*t i)))
      have hD : 0 < max (log₂ beta) 0+2 := by linarith [le_max_right (log₂ beta) 0]
      have hm := mul_le_mul_of_nonneg_left hE hD.le
      have hid : (max (log₂ beta) 0+2)*(energySlope e beta*t i)=e*t i := by
        unfold energySlope
        field_simp [hD.ne']
      rw [hid] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (by linarith [hq i]) hepos.le)
  let R (i : ℕ) := insertionLoss (s i) (q i) A b (n i)
  have hR (i : ℕ) : 0 ≤ R i := (hs i).trans (le_max_left _ _)
  have hlinear : ∀ᶠ i in atTop, R i ≤ (ν+|chi|)*t i := by
    filter_upwards [hbudget,ht.eventually (eventually_ge_atTop 1)] with i hi hti
    have hcabs := neg_le_abs chi
    have hm := mul_le_mul_of_nonneg_left hti (abs_nonneg chi)
    dsimp only [R]
    nlinarith [hi.1]
  have hweak := weak_log_of_linear_loss ht hR hnlog (ν+|chi|)
    (by linarith [abs_nonneg chi]) hlinear
  have hgood : ∀ᶠ i in atTop, 1 ≤ n i ∧ 0 ≤ t i ∧
      R i ≤ (ν-1)*t i-chi ∧
      (cap=true → (max (log₂ beta) 0+2)*(n i : ℝ) ≤ e*(t i+q i)) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1),
      ht.eventually (eventually_ge_atTop 0),hbudget] with i hni hti hi
    exact ⟨hni,hti,hi.1,hi.2⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgood
  let C : Clock t s q A b :=
    { start := N
      depth := fun j => n (N+j)
      positive := fun j => (hN (N+j) (by omega)).1
      time_nonneg := fun j => (hN (N+j) (by omega)).2.1
      cofinalDepth := hn.comp (tail_cofinal N) }
  refine ⟨C,(fun j => by cases hflag : cap <;> simp [hflag,C,n,z,u,energyCappedDepth,fixedDepth]),
    (fun j => (hN (N+j) (by omega)).2.2.1),hweak.comp (tail_cofinal N),
    (fun hc j => (hN (N+j) (by omega)).2.2.2 hc),?_⟩
  intro gamma hgamma hqzero
  have hg0 : 0 < gamma := zero_lt_one.trans hgamma
  have hg : 0 < log₂ gamma := div_pos (Real.log_pos hgamma) log_two_pos
  cases hc : cap with
  | false =>
    change ∃ c : ℝ, 0 < c ∧ ∀ j,
      c*exp₂ (((ν-1)*log₂ gamma/b)*t (C.start+j)) ≤ gamma^(C.depth j)
    let c := exp₂ (-((chi+A)/b+1)*log₂ gamma)
    refine ⟨c,exp₂_pos _,?_⟩
    intro j
    have hf := (Nat.lt_floor_add_one (u (N+j)/b)).le
    have hpow : ((ν-1)*log₂ gamma/b)*t (N+j)-((chi+A)/b+1)*log₂ gamma ≤
        log₂ gamma*(n (N+j) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hf hg.le
      have hnexact : n (N+j)=⌊u (N+j)/b⌋₊ := by simp [n,z,hc]
      rw [hnexact]
      simp only [u,fixedMargin,hqzero,sub_zero] at hm ⊢
      simp only [div_eq_mul_inv] at hm ⊢
      linarith only [hm]
    calc
      c*exp₂ (((ν-1)*log₂ gamma/b)*t (C.start+j)) =
          exp₂ (((ν-1)*log₂ gamma/b)*t (N+j)-((chi+A)/b+1)*log₂ gamma) := by
        dsimp only [c,C]
        rw [← exp₂_add]
        congr 1
        ring
      _ ≤ exp₂ (log₂ gamma*(n (N+j) : ℝ)) := exp₂_mono hpow
      _ = gamma^(C.depth j) := exp₂_log₂_nat hg0 _
  | true =>
    simp only [hc]
    change ∀ eta : ℝ, 0 < eta →
      eta < min ((ν-1)/b) (energySlope e beta)*log₂ gamma →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
        c*exp₂ (eta*t (C.start+j)) ≤ gamma^(C.depth j)
    intro eta heta hetarate
    have hepos := hcap hc
    have hmin1 := mul_le_mul_of_nonneg_right (min_le_left ((ν-1)/b) (energySlope e beta)) hg.le
    have hmin2 := mul_le_mul_of_nonneg_right (min_le_right ((ν-1)/b) (energySlope e beta)) hg.le
    have hrate1 : 0 < ((ν-1)/b)*log₂ gamma-eta := by linarith
    have hrate2 : 0 < energySlope e beta*log₂ gamma-eta := by linarith
    refine ⟨1,zero_lt_one,?_⟩
    have htC := ht.comp (tail_cofinal N)
    filter_upwards [(htC.const_mul_atTop hrate1).eventually
        (eventually_ge_atTop (((chi+A)/b+1)*log₂ gamma)),
      (htC.const_mul_atTop hrate2).eventually (eventually_ge_atTop (log₂ gamma))]
      with j hj1 hj2
    dsimp only [Function.comp_apply] at hj1 hj2
    have hleft : eta*t (N+j)+log₂ gamma ≤ log₂ gamma*(u (N+j)/b) := by
      dsimp only [u,fixedMargin]
      rw [hqzero,sub_zero]
      simp only [div_eq_mul_inv] at hj1 ⊢
      linarith only [hj1]
    have hright : eta*t (N+j)+log₂ gamma ≤
        log₂ gamma*(energySlope e beta*t (N+j)) := by linarith only [hj2]
    have hmin : eta*t (N+j)+log₂ gamma ≤ log₂ gamma*(z (N+j)) := by
      have hzexact : z (N+j)=min (u (N+j)/b) (energySlope e beta*t (N+j)) := by
        simp [z,hc]
      rw [hzexact]
      rcases le_total (u (N+j)/b) (energySlope e beta*t (N+j)) with hh|hh
      · simpa only [min_eq_left hh] using hleft
      · simpa only [min_eq_right hh] using hright
    have hf := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (z (N+j))).le hg.le
    have hexp : eta*t (N+j) ≤ log₂ gamma*(n (N+j) : ℝ) := by dsimp only [n]; nlinarith
    simpa only [one_mul,C] using (exp₂_mono hexp).trans_eq (exp₂_log₂_nat hg0 _)

def finiteMargin (t : ℝ) : ℝ := Real.sqrt (log₂ (2+t))
def finiteDepth (t q a A b m : ℝ) : ℕ := ⌊(a*log₂ (2+t)-q-A-m)/b⌋₊

structure BoundedShortages (s q : ℕ → ℝ) : Prop where
  old_nonneg : ∀ i, 0 ≤ s i
  host_nonneg : ∀ i, 0 ≤ q i
  bounded : ∃ S Q : ℝ, ∀ i, s i ≤ S ∧ q i ≤ Q

private theorem log₂_clock_tendsto {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => log₂ (2+t i)) atTop atTop := by
  simpa only [log₂,div_eq_mul_inv,mul_comm] using
    (clock_log_tendsto ht).const_mul_atTop (inv_pos.mpr log_two_pos)

private theorem log₂_clock_div_time {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => log₂ (2+t i)/t i) atTop (𝓝 0) := by
  simpa only [log₂,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_zero] using
    (clock_log_div_time ht).const_mul (Real.log 2)⁻¹

private theorem exp₂_tendsto : Tendsto exp₂ atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop log_two_pos)

private theorem eventual_energy_gate {t q : ℕ → ℝ} {n : ℕ → ℕ}
    (ht : Tendsto t atTop atTop) (hq : ∀ i, 0 ≤ q i)
    (hnt : Tendsto (fun i => (n i : ℝ)/t i) atTop (𝓝 0)) (e beta : ℝ) :
    ∀ᶠ i in atTop, 0 < e →
      (max (log₂ beta) 0+2)*(n i : ℝ) ≤ e*(t i+q i) := by
  by_cases he : 0 < e
  · have hlim : Tendsto (fun i => (max (log₂ beta) 0+2)*((n i : ℝ)/t i))
        atTop (𝓝 0) := by simpa only [mul_zero] using hnt.const_mul (max (log₂ beta) 0+2)
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hlim.eventually (gt_mem_nhds he)] with i hti hi
    intro hei
    have hd : (max (log₂ beta) 0+2)*(n i : ℝ)/t i < e := by
      simpa only [mul_div_assoc] using hi
    have hm := (div_lt_iff₀ hti).mp hd
    nlinarith [mul_nonneg hei.le (hq i)]
  · exact Eventually.of_forall (fun _ hei => (he hei).elim)

/-- Both finite-logarithmic variants use this same scalar constructor.
The supplied margin is nonnegative and sublinear in the ACTUAL log
time. The exact floor loss, not just a rate limit, is retained. -/
private theorem finite_clock_with_margin (t s q m : ℕ → ℝ) (A b e beta a gamma : ℝ)
    (hA : 0 ≤ A) (hb : 0 < b) (ha : 0 < a) (hgamma : 1 < gamma)
    (ht : Tendsto t atTop atTop) (hbounded : BoundedShortages s q)
    (hm : ∀ i, 0 ≤ m i)
    (hmlog : Tendsto (fun i => m i/log₂ (2+t i)) atTop (𝓝 0)) :
    ∃ C : Clock t s q A b,
      (∀ j, C.depth j=finiteDepth (t (C.start+j)) (q (C.start+j)) a A b (m (C.start+j))) ∧
      (∀ j, C.loss j ≤ a*log₂ (2+t (C.start+j))-m (C.start+j)) ∧
      C.SublinearLoss ∧ (0 < e → C.EnergyGate e beta) ∧
      (∀ j, 1 ≤ C.envelope j ∧ C.envelope j ≤ 2*(2+t (C.start+j))) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ j,
        c*(2+t (C.start+j))^(a*(log₂ gamma/b))*
          exp₂ (-(log₂ gamma/b)*m (C.start+j)) ≤ gamma^(C.depth j) := by
  obtain ⟨S,Q,hSQ⟩ := hbounded.bounded
  let L (i : ℕ) := log₂ (2+t i)
  let z (i : ℕ) := (a*L i-q i-A-m i)/b
  let n (i : ℕ) := ⌊z i⌋₊
  let R (i : ℕ) := insertionLoss (s i) (q i) A b (n i)
  have hL : Tendsto L atTop atTop := log₂_clock_tendsto ht
  have hLt : Tendsto (fun i => L i/t i) atTop (𝓝 0) := log₂_clock_div_time ht
  have hinvL : Tendsto (fun i => (L i)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hL
  have hr : Tendsto (fun i => (m i+(Q+A))/L i) atTop (𝓝 0) := by
    have hc : Tendsto (fun i => (Q+A)/L i) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using hinvL.const_mul (Q+A)
    simpa only [add_div,add_zero] using hmlog.add hc
  have hz : Tendsto z atTop atTop := by
    have hbase := (linear_minus_sublinear_tendsto hL hr ha).const_mul_atTop (inv_pos.mpr hb)
    apply tendsto_atTop_mono' atTop _ hbase
    exact Eventually.of_forall (fun i => by
      calc
        b⁻¹*(a*L i-(m i+(Q+A))) = (a*L i-(m i+(Q+A)))/b := by ring
        _ ≤ z i := div_le_div_of_nonneg_right (by linarith [(hSQ i).2]) hb.le)
  have hn : Tendsto n atTop atTop := tendsto_nat_floor_atTop.comp hz
  have hnt : Tendsto (fun i => (n i : ℝ)/t i) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => (a/b)*(L i/t i)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hLt.const_mul (a/b)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
      exact div_nonneg (Nat.cast_nonneg _) hi.le
    · filter_upwards [ht.eventually (eventually_gt_atTop 0),
        hz.eventually (eventually_ge_atTop 0)] with i hti hzi
      have hf : (n i : ℝ) ≤ z i := Nat.floor_le hzi
      have hzupper : z i ≤ a*L i/b := by
        apply div_le_div_of_nonneg_right _ hb.le
        linarith [hbounded.host_nonneg i,hm i]
      calc
        _ ≤ (a*L i/b)/t i := div_le_div_of_nonneg_right (hf.trans hzupper) hti.le
        _ = _ := by ring
  have ham : Tendsto (fun i => a*L i-m i) atTop atTop :=
    linear_minus_sublinear_tendsto hL hmlog ha
  have hbudget : ∀ᶠ i in atTop, R i ≤ a*L i-m i := by
    filter_upwards [ham.eventually (eventually_ge_atTop S),
      hz.eventually (eventually_ge_atTop 0)] with i hSi hzi
    have hf : (n i : ℝ) ≤ z i := Nat.floor_le hzi
    have hcost : b*(n i : ℝ) ≤ a*L i-q i-A-m i := by
      simpa only [mul_comm] using (le_div_iff₀ hb).mp hf
    exact max_le ((hSQ i).1.trans hSi) (by nlinarith)
  have hR (i : ℕ) : 0 ≤ R i := (hbounded.old_nonneg i).trans (le_max_left _ _)
  have hRt : Tendsto (fun i => R i/t i) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => a*(L i/t i)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hLt.const_mul a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
      exact div_nonneg (hR i) hi.le
    · filter_upwards [ht.eventually (eventually_gt_atTop 0),hbudget] with i hti hi
      simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right (hi.trans (sub_le_self _ (hm i))) hti.le
  have hsmall : ∀ᶠ i in atTop, R i ≤ t i := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hRt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hti hi
    have h := (div_lt_iff₀ hti).mp hi
    linarith
  have hgate := eventual_energy_gate ht hbounded.host_nonneg hnt e beta
  have hgood : ∀ᶠ i in atTop, 1 ≤ n i ∧ 0 ≤ t i ∧ R i ≤ a*L i-m i ∧
      R i ≤ t i ∧ (0 < e → (max (log₂ beta) 0+2)*(n i : ℝ) ≤ e*(t i+q i)) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1),
      ht.eventually (eventually_ge_atTop 0),hbudget,hsmall,hgate] with i hni hti hbi hsi hgi
    exact ⟨hni,hti,hbi,hsi,hgi⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgood
  let C : Clock t s q A b :=
    { start := N
      depth := fun j => n (N+j)
      positive := fun j => (hN (N+j) (by omega)).1
      time_nonneg := fun j => (hN (N+j) (by omega)).2.1
      cofinalDepth := hn.comp (tail_cofinal N) }
  refine ⟨C,(fun _ => rfl),(fun j => (hN (N+j) (by omega)).2.2.1),
    hRt.comp (tail_cofinal N),(fun hei j => (hN (N+j) (by omega)).2.2.2.2 hei),?_,?_⟩
  · intro j
    have hti := (hN (N+j) (by omega)).2.1
    have hsmalli := (hN (N+j) (by omega)).2.2.2.1
    have hl2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh
      exact hh
    change 1 ≤ 1+Real.log 2*(t (N+j)+R (N+j)) ∧
      1+Real.log 2*(t (N+j)+R (N+j)) ≤ 2*(2+t (N+j))
    constructor
    · linarith [mul_nonneg log_two_pos.le (add_nonneg hti (hR (N+j)))]
    · have hh := mul_le_mul_of_nonneg_right hl2 (add_nonneg hti (hR (N+j)))
      nlinarith
  · let c := exp₂ (-log₂ gamma*((Q+A)/b+1))
    refine ⟨c,exp₂_pos _,?_⟩
    intro j
    have hg0 : 0 < gamma := zero_lt_one.trans hgamma
    have hg : 0 < log₂ gamma := div_pos (Real.log_pos hgamma) log_two_pos
    have hti := (hN (N+j) (by omega)).2.1
    have hx : 0 < 2+t (N+j) := by linarith
    have hf := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (z (N+j))).le hg.le
    have hqbound := mul_le_mul_of_nonneg_left (hSQ (N+j)).2 (div_nonneg hg.le hb.le)
    have hexp : -log₂ gamma*((Q+A)/b+1)+
        log₂ (2+t (N+j))*(a*(log₂ gamma/b))-(log₂ gamma/b)*m (N+j) ≤
          log₂ gamma*(n (N+j) : ℝ) := by
      dsimp only [z,L,n] at hf ⊢
      simp only [div_eq_mul_inv] at hf hqbound ⊢
      linarith only [hf,hqbound]
    calc
      c*(2+t (C.start+j))^(a*(log₂ gamma/b))*
          exp₂ (-(log₂ gamma/b)*m (C.start+j)) =
          exp₂ (-log₂ gamma*((Q+A)/b+1)+
            log₂ (2+t (N+j))*(a*(log₂ gamma/b))-(log₂ gamma/b)*m (N+j)) := by
        dsimp only [c,C]
        rw [← exp₂_log₂_mul hx,← exp₂_add,← exp₂_add]
        congr 1
        ring
      _ ≤ exp₂ (log₂ gamma*(n (N+j) : ℝ)) := exp₂_mono hexp
      _ = gamma^(C.depth j) := exp₂_log₂_nat hg0 _

theorem finite_log_clock (t s q : ℕ → ℝ) (A b e beta a gamma : ℝ)
    (hA : 0 ≤ A) (hb : 0 < b) (he : 0 ≤ e) (hbeta : 0 < beta)
    (ha : 0 < a) (hgamma : 1 < gamma)
    (ht : Tendsto t atTop atTop) (hbounded : BoundedShortages s q) :
    ∃ C : Clock t s q A b,
      (∀ j, C.depth j = finiteDepth (t (C.start+j)) (q (C.start+j))
        a A b (finiteMargin (t (C.start+j)))) ∧
      (∀ j, C.loss j ≤ a*log₂ (2+t (C.start+j))-finiteMargin (t (C.start+j))) ∧
      Tendsto (fun j => finiteMargin (t (C.start+j))) atTop atTop ∧
      C.SublinearLoss ∧ (0 < e → C.EnergyGate e beta) ∧
      (∀ p : ℝ, p < a*(log₂ gamma/b) →
        Tendsto (fun j => gamma^(C.depth j)/(C.envelope j)^p) atTop atTop) := by
  let m (i : ℕ) := finiteMargin (t i)
  have hL := log₂_clock_tendsto ht
  have hm : ∀ i, 0 ≤ m i := fun i => Real.sqrt_nonneg _
  have hminfty : Tendsto m atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  have hmlog : Tendsto (fun i => m i/log₂ (2+t i)) atTop (𝓝 0) := by
    simpa only [m,finiteMargin,Real.sqrt_div_self] using!
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hminfty
  obtain ⟨C,hdepth,hbudget,hsub,hgate,henvelope,c,hc,hgrowth⟩ :=
    finite_clock_with_margin t s q m A b e beta a gamma hA hb ha hgamma ht hbounded hm hmlog
  refine ⟨C,hdepth,hbudget,hminfty.comp (tail_cofinal C.start),hsub,hgate,?_⟩
  intro p hp
  let κ := log₂ gamma/b
  let P := a*κ
  have hg0 : 0 < gamma := zero_lt_one.trans hgamma
  have hg : 0 < log₂ gamma := div_pos (Real.log_pos hgamma) log_two_pos
  have hκ : 0 < κ := div_pos hg hb
  have htC := ht.comp (tail_cofinal C.start)
  have hLC := hL.comp (tail_cofinal C.start)
  by_cases hp0 : 0 ≤ p
  · have hmargin : Tendsto (fun j => (κ*m (C.start+j))/log₂ (2+t (C.start+j)))
        atTop (𝓝 0) := by
      simpa only [mul_div_assoc,mul_zero] using!
        (hmlog.comp (tail_cofinal C.start)).const_mul κ
    have hexponent : Tendsto (fun j =>
        (P-p)*log₂ (2+t (C.start+j))-κ*m (C.start+j)) atTop atTop :=
      linear_minus_sublinear_tendsto hLC hmargin (sub_pos.mpr hp)
    have htwo : 0 < (2 : ℝ)^p := Real.rpow_pos_of_pos (by norm_num) p
    let c' := c/(2 : ℝ)^p
    have hc' : 0 < c' := div_pos hc htwo
    have hbase := (exp₂_tendsto.comp hexponent).const_mul_atTop hc'
    apply tendsto_atTop_mono _ hbase
    intro j
    have hx : 0 < 2+t (C.start+j) := by linarith [C.time_nonneg j]
    have hE : 0 < C.envelope j := zero_lt_one.trans_le (henvelope j).1
    have hpower : (C.envelope j)^p ≤ (2*(2+t (C.start+j)))^p :=
      Real.rpow_le_rpow hE.le (henvelope j).2 hp0
    have hexp : exp₂ ((P-p)*log₂ (2+t (C.start+j))-κ*m (C.start+j)) =
        (2+t (C.start+j))^(P-p)*exp₂ (-κ*m (C.start+j)) := by
      rw [show (P-p)*log₂ (2+t (C.start+j))-κ*m (C.start+j) =
        log₂ (2+t (C.start+j))*(P-p)+(-κ*m (C.start+j)) by ring,
        exp₂_add,exp₂_log₂_mul hx]
    have hcombine : (2+t (C.start+j))^(P-p)*(2+t (C.start+j))^p =
        (2+t (C.start+j))^P := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hE p)).mpr
    calc
      (c'*exp₂ ((P-p)*log₂ (2+t (C.start+j))-κ*m (C.start+j)))*(C.envelope j)^p ≤
          (c'*exp₂ ((P-p)*log₂ (2+t (C.start+j))-κ*m (C.start+j)))*
            (2*(2+t (C.start+j)))^p :=
        mul_le_mul_of_nonneg_left hpower (mul_nonneg hc'.le (exp₂_pos _).le)
      _ = c*((2+t (C.start+j))^(P-p)*(2+t (C.start+j))^p)*
          exp₂ (-κ*m (C.start+j)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le,hexp]
        dsimp only [c']
        field_simp [htwo.ne'] <;> ring
      _ = c*(2+t (C.start+j))^P*exp₂ (-κ*m (C.start+j)) := by rw [hcombine]
      _ ≤ gamma^(C.depth j) := hgrowth j
  · have hnat : Tendsto (fun j => (C.depth j : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp C.cofinalDepth
    have hbase : Tendsto (fun j => gamma^(C.depth j)) atTop atTop := by
      apply (exp₂_tendsto.comp (hnat.const_mul_atTop hg)).congr'
      exact Eventually.of_forall (fun j => by exact exp₂_log₂_nat hg0 _)
    apply tendsto_atTop_mono _ hbase
    intro j
    have hE : 0 < C.envelope j := zero_lt_one.trans_le (henvelope j).1
    have hpower : (C.envelope j)^p ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (henvelope j).1 (le_of_lt (lt_of_not_ge hp0))
    simpa only [div_one] using div_le_div_of_nonneg_left
      (pow_nonneg hg0.le _) (Real.rpow_pos_of_pos hE p) hpower

theorem finite_log_endpoint_clock (t s q : ℕ → ℝ) (A b e beta a gamma Λ : ℝ)
    (hA : 0 ≤ A) (hb : 0 < b) (he : 0 ≤ e) (hbeta : 0 < beta)
    (ha : 0 < a) (hgamma : 1 < gamma) (hΛ : 0 < Λ)
    (ht : Tendsto t atTop atTop) (hbounded : BoundedShortages s q) :
    ∃ C : Clock t s q A b,
      (∀ j, C.depth j = finiteDepth (t (C.start+j)) (q (C.start+j))
        a A b (max (log₂ Λ) 0)) ∧
      (∀ j, C.loss j ≤ a*log₂ (2+t (C.start+j))-max (log₂ Λ) 0) ∧
      C.SublinearLoss ∧ (0 < e → C.EnergyGate e beta) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ j,
        c*(C.envelope j)^(a*(log₂ gamma/b)) ≤ gamma^(C.depth j) := by
  let m := max (log₂ Λ) 0
  have hm : 0 ≤ m := le_max_right _ _
  have hL := log₂_clock_tendsto ht
  have hmlog : Tendsto (fun i => m/log₂ (2+t i)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using!
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hL).const_mul m
  obtain ⟨C,hdepth,hbudget,hsub,hgate,henvelope,c,hc,hgrowth⟩ :=
    finite_clock_with_margin t s q (fun _ => m) A b e beta a gamma hA hb ha hgamma
      ht hbounded (fun _ => hm) hmlog
  refine ⟨C,hdepth,hbudget,hsub,hgate,?_⟩
  let κ := log₂ gamma/b
  let P := a*κ
  have hκ : 0 < κ := div_pos (div_pos (Real.log_pos hgamma) log_two_pos) hb
  have hP : 0 < P := mul_pos ha hκ
  have htwo : 0 < (2 : ℝ)^P := Real.rpow_pos_of_pos (by norm_num) P
  let c' := c*exp₂ (-κ*m)/(2 : ℝ)^P
  have hc' : 0 < c' := div_pos (mul_pos hc (exp₂_pos _)) htwo
  refine ⟨c',hc',?_⟩
  intro j
  have hx : 0 < 2+t (C.start+j) := by linarith [C.time_nonneg j]
  have hE : 0 < C.envelope j := zero_lt_one.trans_le (henvelope j).1
  have hpower : (C.envelope j)^P ≤ (2*(2+t (C.start+j)))^P :=
    Real.rpow_le_rpow hE.le (henvelope j).2 hP.le
  calc
    c'*(C.envelope j)^P ≤ c'*(2*(2+t (C.start+j)))^P :=
      mul_le_mul_of_nonneg_left hpower hc'.le
    _ = c*(2+t (C.start+j))^P*exp₂ (-κ*m) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      dsimp only [c']
      field_simp [htwo.ne'] <;> ring
    _ ≤ gamma^(C.depth j) := hgrowth j

end RitzPk.Completion.AvailableScales
