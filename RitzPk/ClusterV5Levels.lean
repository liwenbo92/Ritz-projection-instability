import RitzPk.ClusterV5Result
import RitzPk.Completion.Public.SuppliedPowerClock
import RitzPk.IntrinsicBankBuild
import RitzPk.IntrinsicWindows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

theorem late_dyadic (hd : 2 ≤ d) (B : SuppliedMappedFamily Ω) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (N : ℕ)
    (hs : ∀ m : ℕ, N ≤ m → ∃ i, a * dyadic m ≤ (B.mesh i).minDiameter ∧
      (B.mesh i).maxDiameter ≤ b * dyadic m) :
    Windows B 1 (a/b) 1 := by
  let A := |Real.log b|/Real.log 2
  let D := |Real.log a|/Real.log 2
  have hp := log_two_pos
  have ha' : 0 ≤ A := by unfold A; positivity
  have hd' : 0 ≤ D := by unfold D; positivity
  refine ⟨1,A+1+D,N,le_rfl,by positivity,?_⟩
  intro T ht
  let m := ⌈T+A⌉₊
  have hl : T+A ≤ (m:ℝ) := Nat.le_ceil _
  have hu : (m:ℝ) < T+A+1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨i,hi,hi'⟩ := hs m (by exact_mod_cast (show (N:ℝ) ≤ m by linarith))
  have hH := (Completion.Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh i)).2
  have hlow := hi.trans (B.mesh i).minDiameter_le_maxDiameter
  have he (c : ℝ) (hc : 0 < c) :
      Real.log (1/(c*dyadic m))/Real.log 2 = (m:ℝ)-Real.log c/Real.log 2 := by
    have hh := SuppliedPower.dyadic_time one_pos hc m
    rw [SuppliedScale.time,mul_one] at hh
    rw [hh,sub_div,mul_div_cancel_right₀ _ hp.ne']
  refine ⟨i,?_,?_,?_⟩
  · have h := div_le_div_of_nonneg_right
      (Real.log_le_log (one_div_pos.mpr (mul_pos hb (dyadic_pos m))) (one_div_le_one_div_of_le hH hi')) hp.le
    rw [he _ hb] at h
    apply le_trans _ h
    have hA : Real.log b/Real.log 2 ≤ A := div_le_div_of_nonneg_right (le_abs_self _) hp.le
    linarith
  · have h := div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (one_div_le_one_div_of_le
        (mul_pos ha (dyadic_pos m)) hlow)) hp.le
    rw [he _ ha] at h
    apply h.trans
    have hD : -(Real.log a/Real.log 2) ≤ D := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs _) hp.le
    linarith
  · rw [Real.rpow_one]
    exact ((mul_le_mul_of_nonneg_left hi' (div_pos ha hb).le).trans_eq
      (by field_simp : a/b * (b * dyadic m) = a * dyadic m)).trans hi

theorem natural_windows (B : SuppliedMappedFamily Ω) {a K A T : ℝ}
    (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hw : ∀ t : ℝ, T ≤ t → ∃ i, t ≤ Real.log (1/(B.mesh i).maxDiameter) ∧
      Real.log (1/(B.mesh i).maxDiameter) ≤ K*t+A ∧
      a*(B.mesh i).maxDiameter ≤ (B.mesh i).minDiameter) :
    Windows B 1 a 1 := by
  have hp := log_two_pos
  refine ⟨K,A/Real.log 2,T/Real.log 2,hK,by positivity,?_⟩
  intro t ht
  obtain ⟨i,hi,hj,hμ⟩ := hw _ ((div_le_iff₀ hp).mp ht)
  refine ⟨i,(le_div_iff₀ hp).mpr hi,?_,by simpa using hμ⟩
  exact (div_le_div_of_nonneg_right hj hp.le).trans_eq
    (by rw [add_div,← mul_assoc,mul_div_cancel_right₀ _ hp.ne'])

end RitzPk.AffineInterior
