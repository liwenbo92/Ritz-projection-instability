import RitzPk.CornerV5Fixed
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem linear_schedule {a b Λ ν : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ (m M : ℕ) (D : ℝ), 1 ≤ m ∧ 4 < (M:ℝ)*(ν-1) ∧ 0 < D ∧
      Tendsto (fun i => dyadic (m + M*i)) atTop (𝓝 0) ∧
      ∀ (i : ℕ) (h H : ℝ), h ≤ H →
        a * dyadic (m+M*i) * (1/16:ℝ)^i ≤ h → H ≤ b * dyadic (m+M*i) →
        0 < h ∧ H ≤ 1/2 ∧ Λ*H^ν ≤ h ∧ 1+|Real.log h| ≤ D*(1+(i:ℝ)) := by
  let r := (1/16:ℝ)
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  obtain ⟨m₀,hm₀,hsmall⟩ := exists_admissible_start b 1
  obtain ⟨M,hM⟩ := exists_nat_gt (max (scaleSlope r ν) (4/(ν-1)))
  have hM' := (div_lt_iff₀ (sub_pos.mpr hν)).mp ((le_max_right _ _).trans_lt hM)
  have hpos : 0 < M := by
    exact_mod_cast (scaleSlope_pos hr hr' hν).trans ((le_max_left _ _).trans_lt hM)
  obtain ⟨m,hm⟩ := exists_nat_gt (scaleIntercept a b Λ ν m₀)
  have hm' : m₀ ≤ m := by
    exact_mod_cast (le_max_left (m₀:ℝ) (scaleOffset a b Λ ν + 1)).trans hm.le
  let A := 1 + Real.log (1/a) + (m:ℝ)*Real.log 2
  let B := (M:ℝ)*Real.log 2 + Real.log (1/r)
  refine ⟨m,M,1+|A|+|B|,hm₀.trans hm',hM',by positivity,?_,?_⟩
  · apply dyadic_tendsto_zero.comp
    apply tendsto_atTop_mono (f:=fun i : ℕ => i) _ tendsto_id
    exact fun i => (Nat.le_mul_of_pos_left i hpos).trans (Nat.le_add_left _ _)
  intro i h H ho hl hu
  have hs : H ≤ 1/2 := hu.trans ((mul_le_mul_of_nonneg_left
    (dyadic_le_of_le (hm'.trans (Nat.le_add_right m (M*i)))) hb.le).trans hsmall)
  have hp := (mul_pos (mul_pos ha (dyadic_pos _)) (pow_pos hr i)).trans_le hl
  refine ⟨hp,hs,?_,?_⟩
  · have hsel : (selectedScale a b r Λ ν m₀ i : ℝ) ≤ ((m+M*i:ℕ):ℝ) := by
      apply (selectedScale_le_linear hr hr' hν m₀ i).trans
      push_cast
      rw [mul_comm (M:ℝ)]
      exact add_le_add hm.le (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hM.le)
        (Nat.cast_nonneg _))
    have he := selectedScale_ratio_envelope ha hb hr hΛ hν m₀ i
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (hp.trans_le ho) ν)).mp
    apply le_trans he
    apply le_trans _ (diameter_ratio_envelope ν (m+M*i) i ha hb hr hν ho hl hu)
    have := sub_nonneg.mpr hν.le
    gcongr
    norm_num
  · have hi := log_diameter_bound (m+M*i) i ha hr (ho.trans (by linarith)) hl
    push_cast at hi
    have h' : 1+|Real.log h| ≤ A+B*i := by unfold A B; linarith
    apply h'.trans
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self B) (Nat.cast_nonneg (α:=ℝ) i)
    have h₂ := mul_nonneg (abs_nonneg A) (Nat.cast_nonneg (α:=ℝ) i)
    linarith [le_abs_self A,abs_nonneg B,Nat.cast_nonneg (α:=ℝ) i]

end RitzPk.CornerV5
