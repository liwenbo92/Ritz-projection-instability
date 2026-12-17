import RitzMain.Realization.ScaleSelection
import RitzMain.Realization.SameSequenceAsymptotics

/-! Scalar scheduling on the *actual* diameter envelopes. Structural
constants precede grading, and source generation J is not reindexed.
The sufficient energy envelope uses squared gradient norm and exponent
one in the dyadic scale for d≥3; the physical d-dependent exponent d−2
implies it on scales ≤1. ℓ₀ is fixed to 1 in this scalar consumer. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open Filter RitzMain.Analysis.ScaleSelection
open scoped Topology

def linearLevel (n₀ M J : ℕ) : ℕ := n₀+M*J

theorem linearLevel_tendsto (n₀ M : ℕ) (hM : 1 ≤ M) : Tendsto (linearLevel n₀ M) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop N] with J hJ
  have h := Nat.mul_le_mul_right J hM
  simp only [one_mul] at h
  exact hJ.trans (h.trans (Nat.le_add_left _ _))

theorem linearLevel_exists {a b ρ B Λ ν : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) (hΛ : 0 < Λ) (hν : 1 < ν) (mStar : ℕ) :
    ∃ n₀ M : ℕ, mStar ≤ n₀ ∧ 2 ≤ M ∧
      (∀ J, selectedScale a b ρ Λ ν mStar J ≤ linearLevel n₀ M J) ∧
      (∀ J, dyadic (linearLevel n₀ M J)*B^J ≤ (1/4 : ℝ)^J) := by
  have ht := dyadic_tendsto_zero.const_mul B
  have hsmall : ∀ᶠ m : ℕ in atTop, B*dyadic m < (1/4 : ℝ) := by
    exact ht.eventually (gt_mem_nhds (by norm_num : B * 0 < (1/4 : ℝ)))
  obtain ⟨M,hM,hm⟩ := ((eventually_ge_atTop (max 2 ⌈scaleSlope ρ ν⌉₊)).and hsmall).exists
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max (mStar : ℝ) (scaleIntercept a b Λ ν mStar))
  have hM2 : 2 ≤ M := (le_max_left _ _).trans hM
  have hMs : scaleSlope ρ ν ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈scaleSlope ρ ν⌉₊).trans hM)
  have hn : mStar ≤ n₀ := by exact_mod_cast (le_max_left _ _).trans hn₀.le
  refine ⟨n₀,M,hn,hM2,?_,?_⟩
  · intro J
    have h := selectedScale_le_linear (a := a) (b := b) (Λ := Λ) hρ hρ1 hν mStar J
    have h' : (selectedScale a b ρ Λ ν mStar J : ℝ) ≤ (linearLevel n₀ M J : ℝ) := by
      simp only [linearLevel,Nat.cast_add,Nat.cast_mul]
      have h0 := (le_max_right (mStar : ℝ) (scaleIntercept a b Λ ν mStar)).trans hn₀.le
      nlinarith [mul_le_mul_of_nonneg_left hMs (Nat.cast_nonneg J)]
    exact_mod_cast h'
  · intro J
    have hdy : dyadic n₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hbase : 0 ≤ dyadic M*B := mul_nonneg (dyadic_pos M).le hB
    calc
      _ = dyadic n₀*(dyadic M*B)^J := by simp [linearLevel,dyadic,pow_add,pow_mul,mul_pow]; ring
      _ ≤ 1*(1/4 : ℝ)^J := mul_le_mul hdy (pow_le_pow_left₀ hbase (by linarith) _) (pow_nonneg hbase _) (by norm_num)
      _ = _ := one_mul _

/-- Actual mesh-scale finish using the selected threshold and the literal
linear clock. No sparse relabeling; no minimum replaced by a proxy. -/
theorem linearLevel_mesh_finish {a b ρ Λ ν : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hΛ : 0 < Λ) (hν : 1 < ν)
    (mStar n₀ M : ℕ) (hn : mStar ≤ n₀) (hM : 2 ≤ M)
    (hStar : b*dyadic mStar ≤ 1/2)
    (hthreshold : ∀ J, selectedScale a b ρ Λ ν mStar J ≤ linearLevel n₀ M J)
    (μ H : ℕ → ℝ)
    (hmesh : ∀ J, 1 ≤ J → μ J ≤ H J ∧ a*dyadic (linearLevel n₀ M J)*ρ^J ≤ μ J ∧ H J ≤ b*dyadic (linearLevel n₀ M J)) :
    ∃ L : ℝ, 0 < L ∧
      (∀ J, 1 ≤ J → 0 < μ J ∧ Λ*(H J)^ν ≤ μ J ∧ 1+|Real.log (μ J)| ≤ L*(1+(J:ℝ))) ∧
      Tendsto H atTop (𝓝 0) := by
  let L := 2+Real.log (1/a)+(n₀:ℝ)*Real.log 2+(M:ℝ)*Real.log 2+Real.log (1/ρ)
  have hloga := Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using ha1))
  have hlogρ := Real.log_nonneg ((le_div_iff₀ hρ).mpr (by simpa using hρ1.le))
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 < L := by dsimp [L]; linarith [mul_nonneg (Nat.cast_nonneg n₀) hlog2,mul_nonneg (Nat.cast_nonneg M) hlog2]
  have hpos (J : ℕ) (hJ : 1 ≤ J) : 0 < μ J :=
    (mul_pos (mul_pos ha (dyadic_pos _)) (pow_pos hρ _)).trans_le (hmesh J hJ).2.1
  refine ⟨L,hL,?_,?_⟩
  · intro J hJ
    obtain ⟨ho,hl,hu⟩ := hmesh J hJ
    have hlev : mStar ≤ linearLevel n₀ M J := hn.trans (Nat.le_add_right _ _)
    have hh : H J ≤ 1/2 := hu.trans ((mul_le_mul_of_nonneg_left (dyadic_le_of_le hlev) hb.le).trans hStar)
    have he : (selectedScale a b ρ Λ ν mStar J : ℝ)*(ν-1) ≤ (linearLevel n₀ M J : ℝ)*(ν-1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hthreshold J) (by linarith)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
    have hg := (selectedScale_ratio_envelope ha hb hρ hΛ hν mStar J).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (div_nonneg ha.le (Real.rpow_nonneg hb.le _))) (pow_nonneg hρ.le _))
    have hg' := hg.trans (diameter_ratio_envelope ν _ J ha hb hρ hν ho hl hu)
    have hl0 := log_diameter_bound (linearLevel n₀ M J) J ha hρ (ho.trans (hh.trans (by norm_num))) hl
    refine ⟨hpos J hJ,(le_div_iff₀ (Real.rpow_pos_of_pos ((hpos J hJ).trans_le ho) ν)).mp hg',?_⟩
    dsimp [L]
    simp only [linearLevel,Nat.cast_add,Nat.cast_mul] at hl0
    nlinarith [mul_nonneg (Nat.cast_nonneg J) hloga,mul_nonneg (Nat.cast_nonneg J) (mul_nonneg (Nat.cast_nonneg n₀) hlog2)]
  · have ht := (dyadic_tendsto_zero.comp (linearLevel_tendsto n₀ M (by omega))).const_mul b
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using ht) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with J hJ
      exact (hpos J hJ).le.trans (hmesh J hJ).1
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with J hJ
      exact (hmesh J hJ).2.2

/-- From a squared-gradient bound to the source's norm bound. -/
theorem energy_norm_finish (e C : ℝ) (he : 0 ≤ e) (hC : 0 ≤ C) (J : ℕ)
    (h : e^2 ≤ C^2*(1/4 : ℝ)^J) : e ≤ C*(1/2 : ℝ)^J := by
  have hsq : (C*(1/2 : ℝ)^J)^2 = C^2*(1/4 : ℝ)^J := by
    rw [mul_pow,← pow_mul, mul_comm J 2, pow_mul]; norm_num
  rw [← hsq] at h
  by_contra hn
  have hp := mul_pos (show 0 < e-C*(1/2 : ℝ)^J by linarith)
    (show 0 < e+C*(1/2 : ℝ)^J by nlinarith [mul_nonneg hC (pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) J)])
  nlinarith
end RitzPk
