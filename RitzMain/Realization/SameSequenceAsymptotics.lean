import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.ScaleSelection

open Filter
open scoped Topology

theorem tendsto_gain_div_index_rpow {γ : ℝ} (hγ : 1 < γ) (p : ℝ) :
    Tendsto (fun J : ℕ => γ ^ J / (J : ℝ) ^ p) atTop atTop := by
  have h := (tendsto_exp_mul_div_rpow_atTop p (Real.log γ) (Real.log_pos hγ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  convert h using 1
  ext J
  dsimp only [Function.comp_def]
  rw [mul_comm (Real.log γ), Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hγ)]

theorem same_sequence_polylog {γ c B : ℝ} {hMin inputNorm outputNorm : ℕ → ℝ}
    (hγ : 1 < γ) (hc : 0 < c) (hB : 0 < B)
    (hUnit : ∀ J : ℕ, 1 ≤ J → inputNorm J = 1)
    (hLog : ∀ J : ℕ, 1 ≤ J → 1 + |Real.log (hMin J)| ≤ B * (1 + (J : ℝ)))
    (hGrowth : ∀ J : ℕ, 1 ≤ J → c * γ ^ J ≤ outputNorm J) :
    ∀ p : ℝ, 0 ≤ p →
      Tendsto (fun J : ℕ => outputNorm J /
        ((1 + |Real.log (hMin J)|) ^ p * inputNorm J)) atTop atTop ∧
      ∀ C : ℝ, 0 < C → ∀ᶠ J : ℕ in atTop,
        C * (1 + |Real.log (hMin J)|) ^ p * inputNorm J < outputNorm J := by
  intro p hp
  have hTwoB : 0 < 2 * B := mul_pos (by norm_num) hB
  have hlimit : Tendsto (fun J : ℕ => outputNorm J /
        ((1 + |Real.log (hMin J)|) ^ p * inputNorm J)) atTop atTop := by
    have hbase := ((tendsto_gain_div_index_rpow hγ p).atTop_div_const
      (Real.rpow_pos_of_pos hTwoB p)).const_mul_atTop hc
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with J hJ
    have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hJ₀ : 0 < (J : ℝ) := zero_lt_one.trans_le hJ₁
    have hscale : 0 < 1 + |Real.log (hMin J)| :=
      add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
    have hlin : 1 + |Real.log (hMin J)| ≤ (2 * B) * (J : ℝ) := by
      have h := mul_le_mul_of_nonneg_left
        (show 1 + (J : ℝ) ≤ 2 * (J : ℝ) by linarith) hB.le
      exact (hLog J hJ).trans (h.trans_eq (by ring))
    have hpow : 0 < (1 + |Real.log (hMin J)|) ^ p := Real.rpow_pos_of_pos hscale p
    have hg : 0 ≤ c * γ ^ J := mul_nonneg hc.le (pow_nonneg (zero_lt_one.trans hγ).le _)
    calc
      c * (γ ^ J / (J : ℝ) ^ p / (2 * B) ^ p) =
          (c * γ ^ J) / ((2 * B) * (J : ℝ)) ^ p := by
        rw [Real.mul_rpow hTwoB.le hJ₀.le]
        ring
      _ ≤ (c * γ ^ J) / (1 + |Real.log (hMin J)|) ^ p :=
        div_le_div_of_nonneg_left hg hpow (Real.rpow_le_rpow hscale.le hlin hp)
      _ ≤ outputNorm J / (1 + |Real.log (hMin J)|) ^ p :=
        (div_le_div_iff_of_pos_right hpow).mpr (hGrowth J hJ)
      _ = outputNorm J / ((1 + |Real.log (hMin J)|) ^ p * inputNorm J) := by
        rw [hUnit J hJ, mul_one]
  refine ⟨hlimit, fun C _ => ?_⟩
  filter_upwards [hlimit.eventually_gt_atTop C, eventually_ge_atTop (1 : ℕ)] with J hC hJ
  have hden : 0 < (1 + |Real.log (hMin J)|) ^ p * inputNorm J := by
    rw [hUnit J hJ, mul_one]
    exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)) _
  simpa only [mul_assoc] using (lt_div_iff₀ hden).mp hC

def absoluteGain : ℝ := (201 : ℝ) / 200

theorem absoluteGain_gt_one : 1 < absoluteGain := by norm_num [absoluteGain]

theorem absoluteGain_pow_200_gt_two : (2 : ℝ) < absoluteGain ^ (200 : ℕ) := by
  have h100 := one_add_mul_le_pow (a := (1 / 200 : ℝ)) (by norm_num) 100
  have hbase : (1 : ℝ) + 1 / 200 = absoluteGain := by norm_num [absoluteGain]
  have hline : (1 : ℝ) + (100 : ℕ) * (1 / 200) = 3 / 2 := by norm_num
  rw [hbase, hline] at h100
  calc
    (2 : ℝ) < (3 / 2) * (3 / 2) := by norm_num
    _ ≤ absoluteGain ^ (100 : ℕ) * absoluteGain ^ (100 : ℕ) :=
      mul_le_mul h100 h100 (by norm_num) (pow_nonneg (zero_lt_one.trans absoluteGain_gt_one).le _)
    _ = absoluteGain ^ (200 : ℕ) := (pow_add absoluteGain 100 100).symm

def reindex200 (J : ℕ) : ℕ := 200 * J

theorem reindex200_ge (J : ℕ) : J ≤ reindex200 J := by
  unfold reindex200
  omega

theorem reindex200_tendsto_atTop : Tendsto reindex200 atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop N] with J hJ
  exact hJ.trans (reindex200_ge J)

theorem reindex200_log_multiplier (J : ℕ) :
    1 + (reindex200 J : ℝ) ≤ 200 * (1 + (J : ℝ)) := by
  simp only [reindex200, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem two_pow_le_absoluteGain_reindex200 (J : ℕ) :
    (2 : ℝ) ^ J ≤ absoluteGain ^ (reindex200 J) := by
  rw [reindex200, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) absoluteGain_pow_200_gt_two.le _

/-- The very same family at indices `200 * J` retains all positive-index
properties and has growth at least `c * 2 ^ J` with log constant `200 * B`.
The supplied property can express the other mesh and domain conclusions
pointwise at each original index. -/
theorem gain_two_same_sequence {c B : ℝ}
    {hMin hMax inputNorm outputNorm : ℕ → ℝ} (P : ℕ → Prop)
    (hc : 0 < c) (hB : 0 < B)
    (hP : ∀ J : ℕ, 1 ≤ J → P J)
    (hMaxT : Tendsto hMax atTop (𝓝 0))
    (hUnit : ∀ J : ℕ, 1 ≤ J → inputNorm J = 1)
    (hLog : ∀ J : ℕ, 1 ≤ J → 1 + |Real.log (hMin J)| ≤ B * (1 + (J : ℝ)))
    (hGrowth : ∀ J : ℕ, 1 ≤ J → c * absoluteGain ^ J ≤ outputNorm J) :
    0 < 200 * B ∧
    (∀ J : ℕ, 1 ≤ J → P (reindex200 J) ∧ inputNorm (reindex200 J) = 1 ∧
      c * (2 : ℝ) ^ J ≤ outputNorm (reindex200 J) ∧
      1 + |Real.log (hMin (reindex200 J))| ≤ (200 * B) * (1 + (J : ℝ))) ∧
    Tendsto (hMax ∘ reindex200) atTop (𝓝 0) ∧
    ∀ p : ℝ, 0 ≤ p →
      Tendsto (fun J : ℕ => outputNorm (reindex200 J) /
        ((1 + |Real.log (hMin (reindex200 J))|) ^ p * inputNorm (reindex200 J))) atTop atTop ∧
      ∀ C : ℝ, 0 < C → ∀ᶠ J : ℕ in atTop,
        C * (1 + |Real.log (hMin (reindex200 J))|) ^ p * inputNorm (reindex200 J) <
          outputNorm (reindex200 J) := by
  have hPos (J : ℕ) (hJ : 1 ≤ J) : 1 ≤ reindex200 J := hJ.trans (reindex200_ge J)
  have hB' : 0 < 200 * B := mul_pos (by norm_num) hB
  have hG (J : ℕ) (hJ : 1 ≤ J) :
      c * (2 : ℝ) ^ J ≤ outputNorm (reindex200 J) :=
    (mul_le_mul_of_nonneg_left (two_pow_le_absoluteGain_reindex200 J) hc.le).trans
      (hGrowth _ (hPos J hJ))
  have hL (J : ℕ) (hJ : 1 ≤ J) :
      1 + |Real.log (hMin (reindex200 J))| ≤ (200 * B) * (1 + (J : ℝ)) := by
    calc
      _ ≤ B * (1 + (reindex200 J : ℝ)) := hLog _ (hPos J hJ)
      _ ≤ B * (200 * (1 + (J : ℝ))) :=
        mul_le_mul_of_nonneg_left (reindex200_log_multiplier J) hB.le
      _ = _ := by ring
  refine ⟨hB', fun J hJ => ⟨hP _ (hPos J hJ), hUnit _ (hPos J hJ), hG J hJ, hL J hJ⟩,
    hMaxT.comp reindex200_tendsto_atTop, ?_⟩
  exact same_sequence_polylog (γ := 2) (by norm_num) hc hB'
    (fun J hJ => hUnit _ (hPos J hJ)) hL hG

end RitzMain.Analysis.ScaleSelection
