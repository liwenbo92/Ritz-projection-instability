import RitzPk.Completion.Geometry.GaugeIncrement
import RitzPk.Completion.Geometry.GaugeInversion

/-!
# A small ambient correction with a prescribed scalar increment
Outside the narrow band the prescribed change vanishes and the time
is zero. To compare two times, use the slope at an active endpoint.
In a mixed pair, the correction of the other point is zero. This
removes any need for a path inside a potentially disconnected strip.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)

private theorem choose_time {x : E d} {a u : ℝ} (ha : 0 < a) (haT : a ≤ B.T)
    (hu : |u| ≤ A.c*a) (hoff : x ∉ B.band → u = 0) :
    ∃ t : ℝ, |t| ≤ a ∧ B.increment x t = u ∧ (x ∉ B.band → t = 0) := by
  by_cases hx : x ∈ B.band
  · have hl : |(-a)| ≤ B.T := by rw [abs_neg,abs_of_pos ha]; exact haT
    have hr : |a| ≤ B.T := by rw [abs_of_pos ha]; exact haT
    have hz : |(0:ℝ)| ≤ B.T := by rw [abs_zero]; exact B.time_pos.le
    have h₁ := B.increment_slope hx hl hz (neg_nonpos.mpr ha.le)
    have h₂ := B.increment_slope hx hz hr ha.le
    rw [B.increment_zero,sub_neg_eq_add,zero_add] at h₁
    rw [B.increment_zero,sub_zero,sub_zero] at h₂
    have hc : Continuous (B.increment x) :=
      (B.smooth.continuous.comp (A.ray_continuous x)).sub continuous_const
    have hb : u ∈ Icc (B.increment x (-a)) (B.increment x a) := by
      exact ⟨by linarith only [h₁,(abs_le.mp hu).1],(abs_le.mp hu).2.trans h₂⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (neg_le_self ha.le) hc.continuousOn hb
    exact ⟨t,abs_le.mpr ht,he,fun hn => (hn hx).elim⟩
  · exact ⟨0,by rw [abs_zero]; exact ha.le,(B.increment_zero x).trans (hoff hx).symm,
      fun _ => rfl⟩

/-- The smallness threshold depends on the one fixed level and field. -/
theorem correction_times (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : E d → ℝ, (∀ x, |u x| ≤ δ) →
      (∀ x y, |u x-u y| ≤ δ * dist x y) →
      (∀ x, A.c*B.T/64 < |B.g x| → u x = 0) →
      ∃ τ : E d → ℝ, Continuous τ ∧
        (∀ x, |τ x| ≤ B.T/2) ∧ (∀ x, A.c*B.T/4 < |B.g x| → τ x = 0) ∧
        (∀ x, B.g (A.ray x (τ x)) = B.g x + u x) ∧
        LipschitzWith (1/2 : ℝ≥0) (fun x => τ x • A.V x) := by
  obtain ⟨M,hM,hinc⟩ := B.increment_budget hΩ
  let L : ℝ := (A.L:ℝ)
  have hL : 0 < L := A.L_pos
  let κ := A.c/(8*L)
  have hκ : 0 < κ := div_pos A.c_pos (by positivity)
  let a := min (B.T/2) (κ/M)
  have ha : 0 < a := lt_min (half_pos B.time_pos) (div_pos hκ hM)
  have haT : a ≤ B.T := (min_le_left _ _).trans (half_le_self B.time_pos.le)
  have haM : a*M ≤ κ := (le_div_iff₀ hM).mp (min_le_right _ _)
  let δ := min (A.c*a) κ
  have hδ : 0 < δ := lt_min (mul_pos A.c_pos ha) hκ
  have hdκ : δ ≤ κ := min_le_right _ _
  refine ⟨δ,hδ,?_⟩
  intro u hu hdist hoff
  have hzero (x : E d) (hx : x ∉ B.band) : u x = 0 :=
    hoff x (lt_of_not_ge hx)
  choose τ hτ he hz using fun x => B.choose_time ha haT
    ((hu x).trans (min_le_left _ _)) (hzero x)
  have ht (x : E d) := (hτ x).trans haT
  have active (x : E d) (hx : x ∈ B.band) (y : E d) :
      A.c*|τ x-τ y| ≤ 2*κ * dist x y := by
    apply (B.increment_lower hx (ht x) (ht y)).trans
    rw [he]
    have h₁ := (hdist x y).trans (mul_le_mul_of_nonneg_right hdκ dist_nonneg)
    have h₂ : |u y - B.increment x (τ y)| ≤ κ * dist x y := by
      by_cases hy : y ∈ B.band
      · rw [← he y,abs_sub_comm]
        exact (hinc x hx y hy _ (ht y)).trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (hτ y) hM.le).trans haM) dist_nonneg)
      · rw [hz y hy,hzero y hy,B.increment_zero,sub_zero,abs_zero]
        exact mul_nonneg hκ.le dist_nonneg
    exact (abs_sub_le (u x) (u y) _).trans (by linarith only [h₁,h₂])
  have both (x y : E d) : A.c*|τ x-τ y| ≤ 2*κ * dist x y := by
    by_cases hx : x ∈ B.band
    · exact active x hx y
    by_cases hy : y ∈ B.band
    · rw [abs_sub_comm,dist_comm]
      exact active y hy x
    rw [hz x hx,hz y hy,sub_self,abs_zero,mul_zero]
    positivity
  have hrel : (2*κ/A.c)*L = 1/4 := by
    have hc := A.c_pos
    unfold κ
    field_simp
    <;> ring
  have htime (x y : E d) : |τ x-τ y| ≤ (2*κ/A.c)*dist x y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ A.c_pos,mul_comm _ A.c]
    exact both x y
  let K : ℝ≥0 := ⟨2*κ/A.c,div_nonneg (by positivity) A.c_pos.le⟩
  have hlip : LipschitzWith K τ := LipschitzWith.of_dist_le_mul (fun x y => by
    rw [Real.dist_eq]
    exact htime x y)
  refine ⟨τ,hlip.continuous,fun x => (hτ x).trans (min_le_left _ _),?_,?_,?_⟩
  · intro x hx
    apply hz x
    show ¬ |B.g x| ≤ A.c*B.T/64
    linarith only [hx,mul_pos A.c_pos B.time_pos]
  · intro x
    have heq := he x
    unfold increment at heq
    linarith only [heq]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    have hvar : dist (τ x • A.V y) (τ y • A.V y) ≤ 1/4 * dist x y := by
      rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul (htime x y) (A.size y) (norm_nonneg _) ((abs_nonneg _).trans (htime x y))).trans_eq ?_
      change (2*κ/A.c)*dist x y * L = 1/4 * dist x y
      rw [mul_right_comm,hrel]
    have hbase := (B.shift_error (ht x) x y).trans
      (mul_le_mul_of_nonneg_right B.tiny dist_nonneg)
    exact (dist_triangle _ (τ x • A.V y) _).trans
      (by linarith only [hvar,hbase,(show 0 ≤ dist x y from dist_nonneg)])

end RitzPk.Completion.Geometry.P18.GaugeLevel
