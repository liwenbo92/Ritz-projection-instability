import RitzPk.Completion.Public.PolynomialVolumeTransfer

/-! P04 on the actual volume modulus. The strict slope pays the
coefficient of the derivative estimate with no loss in the threshold. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Filter Set
open AvailableScales FavorableSelection
open scoped Classical Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : BoundaryPresentation Ω q} {R : FixedRealization Ω}

theorem shifted_with_cost {b s K : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hs : (q : ℝ)/b < s) :
    ∀ᶠ n in atTop, K * dyadic (shifted s 0 n)^b ≤ dyadic n^q := by
  have hc := sub_pos.mpr ((div_lt_iff₀ hb).mp hs)
  obtain ⟨N, _, _, hN⟩ := choose_step hc (log₂ K) 0
  filter_upwards [eventually_ge_atTop N] with n hn
  have hslack := hN.trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hn) hc.le)
  have hround := mul_le_mul_of_nonneg_right (shifted_lower s 0 n) hb.le
  rw [dyadic_eq_rpow_neg, dyadic_eq_rpow_neg,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    two_rpow, two_rpow]
  calc
    _ = exp₂ (log₂ K + -(shifted s 0 n : ℝ)*b) := by rw [exp₂_add, exp₂_log₂ hK]
    _ ≤ _ := exp₂_mono (by linarith)

theorem volume_holder_budget (R : FixedRealization Ω) (hq : 1 ≤ q)
    {D α : ℝ} (hD : 0 < D) (ha : 0 < α) (ha1 : α ≤ 1)
    (hcell : ∀ i, TopDerivativeHolder q α (R.mesh.T i).forward (R.mesh.T i).refCell) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, polynomialInterpolationError q
      (fun t => fullVolumeModulus R q (D*t)) (dyadic n) ≤
        K * dyadic n^((q:ℝ)-1+α) := by
  obtain ⟨C, hc, hosc⟩ := fullVolumeModulus_oscillation_bound R ha hcell
  refine ⟨D+C*D^α, by positivity, ?_⟩
  intro n
  have ht := dyadic_pos n
  have ht1 : dyadic n ≤ 1 := AffineInsertionScale.dyadic_le_one n
  have hpow : dyadic n ≤ dyadic n^α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' ht.le ht1 ha.le ha1
  have h := hosc (D * dyadic n)
  rw [abs_of_pos (mul_pos hD ht), Real.mul_rpow hD.le ht.le] at h
  have he : fullVolumeModulus R q (D*dyadic n) ≤ (D+C*D^α)*dyadic n^α := by
    rw [add_mul, mul_assoc C]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hpow hD.le) le_rfl)
  have hq' : (q:ℝ)-1 = ((q-1 : ℕ) : ℝ) := by rw [Nat.cast_sub hq, Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg ht.le (q-1))).trans_eq ?_
  rw [hq', Real.rpow_add ht, Real.rpow_natCast]
  ring

theorem JetTransfer.holder_volume_levels (J : JetTransfer P R) (hq : 1 ≤ q)
    {α D A ν ρ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hP : P.Holder α)
    (hD : 0 < D) (hA : 0 < A) (hρ : 0 < ρ)
    (hν : (q:ℝ)/((q:ℝ)-1+α) < ν) (start gap : ℕ) :
    ∃ W : Levels q (polynomialInterpolationError q
      (fun t => fullVolumeModulus R q (D*t))) start gap, W.Paid A ν ρ := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hb : 0 < (q:ℝ)-1+α := by linarith
  have hp : 1 < (q:ℝ)/((q:ℝ)-1+α) := (lt_div_iff₀ hb).mpr (by linarith)
  obtain ⟨s, hs, hsv⟩ := exists_between hν
  obtain ⟨K, hK, hc⟩ := volume_holder_budget R hq hD ha ha1.le (J.holder ha ha1.le hP)
  have ht : ∀ᶠ n in atTop, polynomialInterpolationError q
      (fun t => fullVolumeModulus R q (D*t)) (dyadic (shifted s 0 n)) ≤ dyadic n^q := by
    filter_upwards [shifted_with_cost hb hK hs] with n hn
    exact (hc _).trans hn
  obtain ⟨W, h, _⟩ := strict_levels (hp.trans hs) hsv hA hρ ht start gap
  exact ⟨W, h⟩

end RitzPk.Completion.Public.PolynomialHistory
