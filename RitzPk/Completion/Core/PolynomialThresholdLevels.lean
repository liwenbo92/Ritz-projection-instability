import RitzPk.Completion.Core.PolynomialLevelSelection

/-!
# Geometry degree thresholds for retained histories

The two strict thresholds use a slope in an open interval. At the continuous
endpoint the exact shift and the initializer come from the fixed realization.
Every comparison includes the full minimum over earlier insertions.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Filter
open scoped Topology

variable {q : ℕ} {A ρ ν : ℝ}

/-- Ceiling the finer exponent can only reduce the error. The power on
the right is a natural power, including in the case q = 1. -/
private theorem shifted_power_bound {b s : ℝ} (hb : 0 < b)
    (hs : (q : ℝ)/b < s) (n : ℕ) :
    dyadic (shifted s 0 n)^b ≤ dyadic n^q := by
  have hlo := mul_le_mul_of_nonneg_right (shifted_lower s 0 n) hb.le
  have hmul := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hb).mp hs).le
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [dyadic_eq_rpow_neg,dyadic_eq_rpow_neg,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

private theorem strict_power_levels {b : ℝ} (hb : 0 < b) (hbq : b < (q : ℝ))
    (hA : 0 < A) (hρ : 0 < ρ) (hν : (q : ℝ)/b < ν) (start gap : ℕ) :
    ∃ W : Levels q (fun t => t^b) start gap, W.Paid A ν ρ := by
  have hp : 1 < (q : ℝ)/b := (lt_div_iff₀ hb).mpr (by simpa only [one_mul] using hbq)
  obtain ⟨s,hs,hsv⟩ := exists_between hν
  obtain ⟨W,hW,_⟩ := strict_levels (q := q) (err := fun t => t^b)
    (hp.trans hs) hsv hA hρ (Eventually.of_forall (shifted_power_bound hb hs)) start gap
  exact ⟨W,hW⟩

/-- P04. The power q − 1 + α stays positive even when q = 1. -/
theorem holder_levels (hq : 1 ≤ q) {α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hA : 0 < A) (hρ : 0 < ρ) (hν : (q : ℝ)/((q : ℝ)-1+α) < ν)
    (start gap : ℕ) :
    ∃ W : Levels q (fun t => t^((q : ℝ)-1+α)) start gap, W.Paid A ν ρ := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact strict_power_levels (q := q) (b := (q : ℝ)-1+α) (by linarith) (by linarith)
    hA hρ hν start gap

/-- P05. The interpolation power is q − 1 and the degree remains q.
The strict inequality is needed to fit the intermediate slope. -/
theorem oneLess_levels (hq : 2 ≤ q) (hA : 0 < A) (hρ : 0 < ρ)
    (hν : (q : ℝ)/((q : ℝ)-1) < ν) (start gap : ℕ) :
    ∃ W : Levels q (fun t => t^((q : ℝ)-1)) start gap, W.Paid A ν ρ := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact strict_power_levels (q := q) (b := (q : ℝ)-1) (by linarith) (by linarith)
    hA hρ hν start gap

/-- P06. At equality the modulus pays for the multiplier-dependent shift.
For larger ν the same selected levels work because all dyadic scales are
at most one. The given dilation is retained inside the volume modulus. -/
theorem continuous_levels {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
    (R : FixedRealization Ω) (hq : 2 ≤ q)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    {D : ℝ} (hD : 0 < D) (hA : 0 < A) (hρ : 0 < ρ)
    (hν : (q : ℝ)/((q : ℝ)-1) ≤ ν) (start gap : ℕ) :
    ∃ W : Levels q (polynomialInterpolationError q (fun x => fullVolumeModulus R q (D*x)))
      start gap, W.Paid A ν ρ := by
  let p := (q : ℝ)/((q : ℝ)-1)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 1 < p := (lt_div_iff₀ (by linarith : 0 < (q : ℝ)-1)).mpr (by linarith)
  obtain ⟨t,M,N,ht,hM,_,hN,_,hoff,h⟩ :=
    critical_reference_clock (a := 1) (C := 1) (D := D) R hq reg
      zero_lt_one hA zero_lt_one hρ gap start
  let m := coarse N M
  let r := shifted p t ∘ m
  have hm (i : ℕ) : N ≤ m i := Nat.le_add_right _ _
  have hstep (i : ℕ) : m (i+1) = m i + M := coarse_gap N M i
  let W : Levels q (polynomialInterpolationError q (fun x => fullVolumeModulus R q (D*x)))
      start gap := {
    m := m
    r := r
    ready := hN.trans (hm 0)
    before := fun i => (h i).1
    step := fun i => (Nat.add_le_add (le_refl (m i)) hM).trans (hstep i).symm.le
    dominates := by
      intro i
      have hr : r i + M ≤ r (i+1) := (h i).2.1
      have hc := hstep i
      omega
    linear := by
      apply affine_bound (f := r) (N := N) (M := M) (c := p) (zero_lt_one.trans hp).le
      intro i
      have hn : t ≤ (p-1)*(m i : ℝ) := hoff.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm i)) (sub_nonneg.mpr hp.le))
      have hu : (r i : ℝ) < p*(m i : ℝ)-t+1 := shifted_upper (m := m i) hn
      change (r i : ℝ) ≤ p*(m i : ℝ)+1
      linarith
    interpolation := by
      intro i
      have hu : 1*(scale 1 r i)^(q-1)*fullVolumeModulus R q (D*scale 1 r i) ≤
          (scale 1 m i)^q := (h i).2.2.2.2.2
      simpa only [scale,unit_scale,one_mul,polynomialInterpolationError] using hu }
  refine ⟨W,?_⟩
  intro j
  have hf : retainedHistoryFloor (scale 1 r) (scale 1 m) ρ j = scale 1 r j :=
    (h j).2.2.2.1
  have hb : A*(scale 1 m j)^p ≤ scale 1 r j := (h j).2.2.2.2.1
  have hunit : dyadic (m j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : dyadic (m j)^ν ≤ dyadic (m j)^p :=
    Real.rpow_le_rpow_of_exponent_ge' (dyadic_pos _).le hunit (zero_lt_one.trans hp).le hν
  change A*dyadic (m j)^ν ≤ retainedHistoryFloor (dyadic ∘ r) (dyadic ∘ m) ρ j
  apply (mul_le_mul_of_nonneg_left hpow hA.le).trans
  simpa only [unit_scale_comp,Function.comp_apply] using hb.trans_eq hf.symm

end RitzPk.Completion.Public.PolynomialHistory
