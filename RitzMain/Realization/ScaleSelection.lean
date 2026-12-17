import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.ScaleSelection

open Filter
open scoped Topology

def dyadic (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

theorem dyadic_pos (m : ℕ) : 0 < dyadic m :=
  pow_pos (by norm_num) _

theorem dyadic_eq_rpow_neg (m : ℕ) : dyadic m = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [dyadic, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div_pow, one_div]

theorem dyadic_tendsto_zero : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem dyadic_le_of_le {m n : ℕ} (hmn : m ≤ n) : dyadic n ≤ dyadic m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn

def threshold (a b τ Λ ν : ℝ) (J : ℕ) : ℝ :=
  ((J : ℝ) * Real.logb 2 (1 / τ) + Real.logb 2 (Λ * b ^ ν / a)) / (ν - 1)

def selectedScale (a b τ Λ ν : ℝ) (mStar J : ℕ) : ℕ :=
  (max (mStar : ℤ) ⌈threshold a b τ Λ ν J⌉).toNat

def scaleSlope (τ ν : ℝ) : ℝ := Real.logb 2 (1 / τ) / (ν - 1)

def scaleOffset (a b Λ ν : ℝ) : ℝ := Real.logb 2 (Λ * b ^ ν / a) / (ν - 1)

def scaleIntercept (a b Λ ν : ℝ) (mStar : ℕ) : ℝ :=
  max (mStar : ℝ) (scaleOffset a b Λ ν + 1)

private theorem threshold_eq (a b τ Λ ν : ℝ) (J : ℕ) :
    threshold a b τ Λ ν J = (J : ℝ) * scaleSlope τ ν + scaleOffset a b Λ ν := by
  unfold threshold scaleSlope scaleOffset
  rw [add_div, mul_div_assoc]

theorem scaleSlope_pos {τ ν : ℝ} (hτ : 0 < τ) (hτ₁ : τ < 1) (hν : 1 < ν) :
    0 < scaleSlope τ ν :=
  div_pos (Real.logb_pos (by norm_num) ((lt_div_iff₀ hτ).mpr (by simpa using hτ₁)))
    (sub_pos.mpr hν)

theorem selectedScale_cast_int (a b τ Λ ν : ℝ) (mStar J : ℕ) :
    (selectedScale a b τ Λ ν mStar J : ℤ) = max (mStar : ℤ) ⌈threshold a b τ Λ ν J⌉ :=
  Int.toNat_of_nonneg ((Int.natCast_nonneg mStar).trans (le_max_left _ _))

theorem selectedScale_ge_start (a b τ Λ ν : ℝ) (mStar J : ℕ) :
    mStar ≤ selectedScale a b τ Λ ν mStar J := by
  have h : (mStar : ℤ) ≤ (selectedScale a b τ Λ ν mStar J : ℤ) := by
    rw [selectedScale_cast_int]
    exact le_max_left _ _
  exact_mod_cast h

theorem threshold_le_selectedScale (a b τ Λ ν : ℝ) (mStar J : ℕ) :
    threshold a b τ Λ ν J ≤ (selectedScale a b τ Λ ν mStar J : ℝ) := by
  apply (Int.le_ceil _).trans
  rw [← Int.cast_natCast, selectedScale_cast_int]
  exact Int.cast_le.mpr (le_max_right _ _)

theorem selectedScale_le_linear {a b τ Λ ν : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ < 1) (hν : 1 < ν) (mStar J : ℕ) :
    (selectedScale a b τ Λ ν mStar J : ℝ) ≤
      scaleIntercept a b Λ ν mStar + (J : ℝ) * scaleSlope τ ν := by
  have hsl : 0 ≤ (J : ℝ) * scaleSlope τ ν :=
    mul_nonneg (Nat.cast_nonneg _) (scaleSlope_pos hτ hτ₁ hν).le
  have hleft : (mStar : ℝ) ≤
      scaleIntercept a b Λ ν mStar + (J : ℝ) * scaleSlope τ ν :=
    (le_max_left _ _).trans (le_add_of_nonneg_right hsl)
  have hright : (⌈threshold a b τ Λ ν J⌉ : ℝ) ≤
      scaleIntercept a b Λ ν mStar + (J : ℝ) * scaleSlope τ ν := by
    apply (Int.ceil_lt_add_one _).le.trans
    rw [threshold_eq]
    have h := le_max_right (mStar : ℝ) (scaleOffset a b Λ ν + 1)
    unfold scaleIntercept
    linarith
  rw [← Int.cast_natCast, selectedScale_cast_int]
  by_cases h : (mStar : ℤ) ≤ ⌈threshold a b τ Λ ν J⌉
  · rw [max_eq_right h]
    exact hright
  · rw [max_eq_left (le_of_not_ge h), Int.cast_natCast]
    exact hleft

theorem selectedScale_tendsto_atTop {a b τ Λ ν : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ < 1) (hν : 1 < ν) (mStar : ℕ) :
    Tendsto (selectedScale a b τ Λ ν mStar) atTop atTop := by
  have hs := scaleSlope_pos hτ hτ₁ hν
  have hlin : Tendsto (fun J : ℕ => (J : ℝ) * scaleSlope τ ν + scaleOffset a b Λ ν)
      atTop atTop :=
    tendsto_atTop_add_const_right atTop _ ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hs)
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [hlin.eventually_ge_atTop (N : ℝ)] with J hJ
  have h := hJ.trans (threshold_eq a b τ Λ ν J).ge
  have h' := h.trans (threshold_le_selectedScale a b τ Λ ν mStar J)
  exact_mod_cast h'

theorem selectedScale_dyadic_tendsto_zero {a b τ Λ ν : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ < 1) (hν : 1 < ν) (mStar : ℕ) :
    Tendsto (fun J => dyadic (selectedScale a b τ Λ ν mStar J)) atTop (𝓝 0) :=
  dyadic_tendsto_zero.comp (selectedScale_tendsto_atTop hτ hτ₁ hν mStar)

theorem exists_admissible_start (b : ℝ) (m₀ : ℕ) :
    ∃ mStar ≥ m₀, b * dyadic mStar ≤ 1 / 2 := by
  have ht : Tendsto (fun m => b * dyadic m) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul b
  obtain ⟨mStar, hm, hm₀⟩ :=
    ((ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_ge_atTop m₀)).exists
  exact ⟨mStar, hm₀, hm.le⟩

theorem selectedScale_ratio_envelope {a b τ Λ ν : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hΛ : 0 < Λ) (hν : 1 < ν)
    (mStar J : ℕ) :
    Λ ≤ a / b ^ ν * (2 : ℝ) ^ ((selectedScale a b τ Λ ν mStar J : ℝ) * (ν - 1)) *
      τ ^ J := by
  have hbν := Real.rpow_pos_of_pos hb ν
  have hτJ := pow_pos hτ J
  have h₁ := mul_pos hΛ hbν
  have h₂ := mul_pos ha hτJ
  have hlog : Real.logb 2 (Λ * b ^ ν / (a * τ ^ J)) =
      (J : ℝ) * Real.logb 2 (1 / τ) + Real.logb 2 (Λ * b ^ ν / a) := by
    rw [Real.logb_div h₁.ne' h₂.ne', Real.logb_mul ha.ne' hτJ.ne',
      Real.logb_pow, Real.logb_div one_ne_zero hτ.ne', Real.logb_one,
      Real.logb_div h₁.ne' ha.ne']
    ring
  have hbound := threshold_le_selectedScale a b τ Λ ν mStar J
  rw [threshold] at hbound
  have hp := (div_le_iff₀ (sub_pos.mpr hν)).mp hbound
  have h := (Real.logb_le_iff_le_rpow (by norm_num) (div_pos h₁ h₂)).mp (hlog.trans_le hp)
  calc
    Λ = (Λ * b ^ ν) / b ^ ν := by field_simp
    _ ≤ ((2 : ℝ) ^ ((selectedScale a b τ Λ ν mStar J : ℝ) * (ν - 1)) *
          (a * τ ^ J)) / b ^ ν :=
      div_le_div_of_nonneg_right ((div_le_iff₀ h₂).mp h) hbν.le
    _ = _ := by ring

theorem dyadic_div_rpow (m : ℕ) (ν : ℝ) :
    dyadic m / dyadic m ^ ν = (2 : ℝ) ^ ((m : ℝ) * (ν - 1)) := by
  have hm : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_sub_one hm.ne']
  unfold dyadic
  rw [one_div_pow, one_div, Real.inv_rpow hm.le]
  rw [div_inv_eq_mul, div_eq_mul_inv, mul_comm]

theorem diameter_ratio_envelope {a b τ hMin hMax : ℝ} (ν : ℝ) (m J : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hν : 1 < ν)
    (horder : hMin ≤ hMax) (hLower : a * dyadic m * τ ^ J ≤ hMin)
    (hUpper : hMax ≤ b * dyadic m) :
    a / b ^ ν * (2 : ℝ) ^ ((m : ℝ) * (ν - 1)) * τ ^ J ≤ hMin / hMax ^ ν := by
  have hδ := dyadic_pos m
  have hMinPos := (mul_pos (mul_pos ha hδ) (pow_pos hτ J)).trans_le hLower
  have hMaxPos := hMinPos.trans_le horder
  calc
    _ = (a * dyadic m * τ ^ J) / (b * dyadic m) ^ ν := by
      rw [Real.mul_rpow hb.le hδ.le, ← dyadic_div_rpow m ν]
      ring
    _ ≤ hMin / (b * dyadic m) ^ ν :=
      div_le_div_of_nonneg_right hLower (Real.rpow_nonneg (mul_nonneg hb.le hδ.le) ν)
    _ ≤ _ := div_le_div_of_nonneg_left hMinPos.le (Real.rpow_pos_of_pos hMaxPos ν)
      (Real.rpow_le_rpow hMaxPos.le hUpper (zero_le_one.trans hν.le))

theorem log_diameter_bound {a τ hMin : ℝ} (m J : ℕ)
    (ha : 0 < a) (hτ : 0 < τ) (hMin₁ : hMin ≤ 1)
    (hLower : a * dyadic m * τ ^ J ≤ hMin) :
    1 + |Real.log hMin| ≤ 1 + Real.log (1 / a) + (m : ℝ) * Real.log 2 +
      (J : ℝ) * Real.log (1 / τ) := by
  have hδ := dyadic_pos m
  have hτJ := pow_pos hτ J
  have hpos := mul_pos (mul_pos ha hδ) hτJ
  have hlog := Real.log_le_log hpos hLower
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
  rw [Real.log_mul (mul_pos ha hδ).ne' hτJ.ne', Real.log_mul ha.ne' hδ.ne'] at hlog
  rw [dyadic, Real.log_pow, Real.log_pow, hhalf] at hlog
  rw [abs_of_nonpos (Real.log_nonpos (hpos.trans_le hLower).le hMin₁),
    Real.log_div one_ne_zero ha.ne', Real.log_div one_ne_zero hτ.ne', Real.log_one,
    zero_sub, zero_sub]
  linarith

def logConstant (a b τ Λ ν : ℝ) (mStar : ℕ) : ℝ :=
  (1 + Real.log (1 / a) + scaleIntercept a b Λ ν mStar * Real.log 2) +
    (scaleSlope τ ν * Real.log 2 + Real.log (1 / τ))

theorem logConstant_pos {a b τ Λ ν : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hτ : 0 < τ) (hτ₁ : τ < 1) (hν : 1 < ν) (mStar : ℕ) :
    0 < logConstant a b τ Λ ν mStar := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloga := Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using ha₁))
  have hlogτ := Real.log_nonneg ((le_div_iff₀ hτ).mpr (by simpa using hτ₁.le))
  have hi : 0 ≤ scaleIntercept a b Λ ν mStar :=
    (Nat.cast_nonneg mStar).trans (le_max_left _ _)
  have hs := scaleSlope_pos hτ hτ₁ hν
  unfold logConstant
  linarith [mul_nonneg hi hlog₂.le, mul_nonneg hs.le hlog₂.le]

theorem selected_log_diameter_bound {a b τ Λ ν hMin : ℝ} (mStar J : ℕ)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hτ : 0 < τ) (hτ₁ : τ < 1) (hν : 1 < ν)
    (hMin₁ : hMin ≤ 1) (hLower : a * dyadic (selectedScale a b τ Λ ν mStar J) * τ ^ J ≤ hMin) :
    1 + |Real.log hMin| ≤ logConstant a b τ Λ ν mStar * (1 + (J : ℝ)) := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloga := Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using ha₁))
  have hlogτ := Real.log_nonneg ((le_div_iff₀ hτ).mpr (by simpa using hτ₁.le))
  have hi : 0 ≤ scaleIntercept a b Λ ν mStar :=
    (Nat.cast_nonneg mStar).trans (le_max_left _ _)
  have hs := scaleSlope_pos hτ hτ₁ hν
  have hA : 0 ≤ 1 + Real.log (1 / a) + scaleIntercept a b Λ ν mStar * Real.log 2 := by
    linarith [mul_nonneg hi hlog₂.le]
  have hB : 0 ≤ scaleSlope τ ν * Real.log 2 + Real.log (1 / τ) :=
    add_nonneg (mul_nonneg hs.le hlog₂.le) hlogτ
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right
    (selectedScale_le_linear (a := a) (b := b) (Λ := Λ) hτ hτ₁ hν mStar J) hlog₂.le
  have hl := log_diameter_bound (selectedScale a b τ Λ ν mStar J) J ha hτ hMin₁ hLower
  unfold logConstant
  nlinarith [mul_nonneg hA hJ]

/-- The selected natural scale and log constant work for every physical
diameter sequence that supplies the displayed geometric envelopes. -/
theorem exists_scale_schedule {a b τ : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hb₁ : 1 ≤ b) (hτ : 0 < τ) (hτ₁ : τ < 1)
    (mStar : ℕ) (hStar : b * dyadic mStar ≤ 1 / 2) :
    ∀ (Λ ν : ℝ), 0 < Λ → 1 < ν →
      ∃ (m : ℕ → ℕ) (B : ℝ), 0 < B ∧
        (∀ J, mStar ≤ m J) ∧ Tendsto m atTop atTop ∧
        Tendsto (fun J => dyadic (m J)) atTop (𝓝 0) ∧
        ∀ (hMin hMax : ℕ → ℝ),
          (∀ J : ℕ, 1 ≤ J → hMin J ≤ hMax J ∧
            a * dyadic (m J) * τ ^ J ≤ hMin J ∧ hMax J ≤ b * dyadic (m J)) →
          (∀ J : ℕ, 1 ≤ J → 0 < hMin J ∧ hMax J ≤ 1 / 2 ∧
            Λ * (hMax J) ^ ν ≤ hMin J ∧ 1 + |Real.log (hMin J)| ≤ B * (1 + (J : ℝ))) ∧
          Tendsto hMax atTop (𝓝 0) := by
  intro Λ ν hΛ hν
  let m := selectedScale a b τ Λ ν mStar
  let B := logConstant a b τ Λ ν mStar
  have hB : 0 < B := logConstant_pos ha ha₁ hτ hτ₁ hν mStar
  have hm (J : ℕ) : mStar ≤ m J := selectedScale_ge_start a b τ Λ ν mStar J
  have hmT : Tendsto m atTop atTop := selectedScale_tendsto_atTop hτ hτ₁ hν mStar
  have hδ : Tendsto (fun J => dyadic (m J)) atTop (𝓝 0) := dyadic_tendsto_zero.comp hmT
  refine ⟨m, B, hB, hm, hmT, hδ, fun hMin hMax hD => ?_⟩
  have hb : 0 < b := zero_lt_one.trans_le hb₁
  have hMinPos (J : ℕ) (hJ : 1 ≤ J) : 0 < hMin J :=
    (mul_pos (mul_pos ha (dyadic_pos (m J))) (pow_pos hτ J)).trans_le (hD J hJ).2.1
  constructor
  · intro J hJ
    obtain ⟨horder, hl, hu⟩ := hD J hJ
    have hhalf := hu.trans ((mul_le_mul_of_nonneg_left (dyadic_le_of_le (hm J)) hb.le).trans hStar)
    have hmax := (hMinPos J hJ).trans_le horder
    have hratio := (selectedScale_ratio_envelope ha hb hτ hΛ hν mStar J).trans
      (diameter_ratio_envelope ν (m J) J ha hb hτ hν horder hl hu)
    refine ⟨hMinPos J hJ, hhalf, (le_div_iff₀ (Real.rpow_pos_of_pos hmax ν)).mp hratio, ?_⟩
    exact selected_log_diameter_bound mStar J ha ha₁ hτ hτ₁ hν
      (horder.trans (hhalf.trans (by norm_num))) hl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hδ.const_mul b) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with J hJ
      exact (hMinPos J hJ).le.trans (hD J hJ).1
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with J hJ
      exact (hD J hJ).2.2

end RitzMain.Analysis.ScaleSelection
