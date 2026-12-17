import V09Audit.Windows

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace RitzPk.Resolution.V09.Window
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Set MeasureTheory Metric Filter
open Completion.Public.SuppliedNormalized
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {A : AffineBasis (Fin (d+1)) ℝ (E d)} {L : ℝ} {K : Set (E d)}
  {hd : 2 ≤ d} {P : InsertionConstants} {l Λ ν a r δ : ℝ}

open RitzMain.Analysis.ScaleSelection

theorem dyadic_time {H b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ}
    (h : b*dyadic m ≤ H) (h' : H ≤ c*dyadic m) :
    (m:ℝ)*Real.log 2 - Real.log c ≤ Real.log (1/H) ∧
    Real.log (1/H) ≤ (m:ℝ)*Real.log 2 - Real.log b := by
  have hp := dyadic_pos m
  have h1 := Real.log_le_log (mul_pos hb hp) h
  have h2 := Real.log_le_log ((mul_pos hb hp).trans_le h) h'
  rw [Real.log_mul hb.ne' hp.ne',dyadic,Real.log_pow,one_div,Real.log_inv] at h1
  rw [Real.log_mul hc.ne' hp.ne',dyadic,Real.log_pow,one_div,Real.log_inv] at h2
  rw [one_div,Real.log_inv]
  constructor <;> linarith only [h1,h2]

theorem dyadic_schedule (hd : 2 ≤ d) (hk : 1 ≤ k)
    (A : AffineBasis (Fin (d+1)) ℝ (E d)) (hL : 1 ≤ L) :
    ∃ (P : InsertionConstants) (l : ℝ), 0 < l ∧
    ∀ {K : Set (E d)} (X : ℕ → Host A L K) (Λ ν a r b c : ℝ),
    0 < Λ → 1 < ν → 0 < a → r < ν → 0 < b → 0 < c →
    (∀ᶠ m in atTop, b*dyadic m ≤ (X m).H ∧ (X m).H ≤ c*dyadic m ∧ Fits Λ ν a r (X m)) →
    ∃ (m₀ M : ℕ) (B : ℝ), 0 < M ∧ 0 < B ∧
    ∃ Y : ∀ j, Work hd k P l (X (m₀+M*j)) j,
      Tendsto (fun j => (Y j).Y.mesh.maxDiameter) atTop (𝓝 0) ∧
      ∀ j, Attains Λ ν (X (m₀+M*j)) j (Y j) ∧
        1 + |Real.log (Y j).Y.mesh.minDiameter| ≤ B*(1+(j:ℝ)) := by
  obtain ⟨P,l,hl,go⟩ := stock hd hk A hL
  refine ⟨P,l,hl,?_⟩
  intro K X Λ ν a r b c hΛ hν ha hr hb hc hs
  obtain ⟨δ,hδ,hp,he⟩ := allowance P hr
  obtain ⟨T,hT,hth⟩ := threshold P ha hΛ hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨p,hp⟩ := exists_nat_gt ((T+Real.log c)/Real.log 2)
  obtain ⟨M,hM⟩ := exists_nat_gt ((1/δ)/Real.log 2)
  have hp' := (div_lt_iff₀ h2).mp hp
  have hM' := (div_lt_iff₀ h2).mp hM
  have hm : 0 < M := Nat.cast_pos.mp (lt_trans (by positivity) hM)
  let m₀ := N+p
  let m := fun j : ℕ => m₀+M*j
  let Y := fun j => Classical.choice (go (X (m j)) j)
  let B := 1+|Real.log Λ| + ν*(((m₀:ℝ)+M)*Real.log 2 + |Real.log b|)
  have hv := zero_lt_one.trans hν
  have hlim : Tendsto (fun j => m j) atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_mul_of_pos_left j hm).trans (Nat.le_add_left _ _)) tendsto_id
  have hbase : Tendsto (fun j => c*dyadic (m j)) atTop (𝓝 0) := by
    simpa only [mul_zero,dyadic,Function.comp_apply] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num : (1:ℝ)/2<1)).comp hlim).const_mul c
  have ready (j) := hN (m j) ((Nat.le_add_right N p).trans (Nat.le_add_right _ _))
  refine ⟨m₀,M,B,hm,by unfold B; positivity,Y,squeeze_zero
    (fun j => (FixedChart.diameters_pos (by omega) _).2.le)
    (fun j => (Y j).Y.maximumUpper.trans (ready j).2.1) hbase,?_⟩
  intro j
  obtain ⟨h1,h3,h4⟩ := ready j
  obtain ⟨lo,up⟩ := dyadic_time hb hc h1 h3
  change _ ≤ (X (m j)).t at lo
  change (X (m j)).t ≤ _ at up
  have hcast : (m j : ℝ) = m₀ + (M:ℝ)*j := by simp only [m,Nat.cast_add,Nat.cast_mul]
  rw [hcast] at lo up
  have hl : T + 1/δ*j ≤ (X (m j)).t := by
    have hp0 : (p:ℝ) ≤ m₀ := Nat.cast_le.mpr (Nat.le_add_left _ _)
    linarith only [lo,hp',mul_le_mul_of_nonneg_right hp0 h2.le,
      mul_le_mul_of_nonneg_right hM'.le (Nat.cast_nonneg j)]
  have ht := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/δ*(j:ℝ))).trans hl
  obtain ⟨hu,hd'⟩ := hth _ (FixedChart.diameters_pos (by omega : 0 < d) (X (m j)).R.mesh).2 ht
  have hn : (j:ℝ) ≤ δ*(X (m j)).t := by
    rw [mul_comm,← div_le_iff₀ hδ,show (j:ℝ)/δ = 1/δ*j by ring]
    exact (le_add_of_nonneg_left hT.le).trans hl
  have h := finish hΛ hν ha _ h4 hu hd' (half_gate he) hn (Y j)
  refine ⟨h,(log_bound _ hΛ (Y j) h hu).trans ?_⟩
  unfold B
  linarith only [mul_le_mul_of_nonneg_left up hv.le,
    mul_le_mul_of_nonneg_left (neg_le_abs (Real.log b)) hv.le,
    show 0 ≤ (1+|Real.log Λ|+ν*((m₀:ℝ)*Real.log 2+|Real.log b|))*j by positivity,
    show 0 ≤ ν*M*Real.log 2 by positivity]

end RitzPk.Resolution.V09.Window
end
