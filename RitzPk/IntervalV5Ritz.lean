import RitzPk.IntervalV5Chord
noncomputable section
set_option autoImplicit false
namespace RitzPk.IntervalV5
open Set MeasureTheory Finset

def slopeAt (t v : ℕ → ℝ) (i : ℕ) := (v (i+1) - v i)/(t (i+1) - t i)

def Solves (N : ℕ) (t : ℕ → ℝ) (g : ℝ → ℝ) (v : ℕ → ℝ) : Prop :=
  v 0 = 0 ∧ v N = 0 ∧ ∀ w : ℕ → ℝ, w 0 = 0 → w N = 0 →
    ∑ i ∈ range N, (∫ _x in t i..t (i+1), slopeAt t v i * slopeAt t w i) =
    ∑ i ∈ range N, (∫ x in t i..t (i+1), g x * slopeAt t w i)

variable {N : ℕ} {t : ℕ → ℝ} {u g : ℝ → ℝ} {v : ℕ → ℝ}

theorem nodal (ht : ∀ i, i < N → t i < t (i+1)) (h₀ : u (t 0) = 0) (hN : u (t N) = 0)
    (hc : ∀ i, i < N → ContinuousOn u (Icc (t i) (t (i+1))))
    (hd : ∀ i, i < N → ∀ x ∈ Ioo (t i) (t (i+1)), HasDerivAt u (g x) x)
    (hg : ∀ i, i < N → IntervalIntegrable g volume (t i) (t (i+1))) :
    Solves N t g (u ∘ t) := by
  refine ⟨h₀,hN,fun w _ _ => sum_congr rfl ?_⟩
  intro i hi
  have h := mem_range.mp hi
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (ht i h).le (hc i h) (hd i h) (hg i h)]
  rw [← mul_assoc, slopeAt, mul_div_cancel₀ _ (sub_pos.mpr (ht i h)).ne']
  rfl

theorem unique (ht : ∀ i, i < N → t i < t (i+1)) {w : ℕ → ℝ}
    (hv : Solves N t g v) (hw : Solves N t g w) : ∀ i, i ≤ N → v i = w i := by
  let e := v - w
  have he₀ : e 0 = 0 := sub_eq_zero.mpr (hv.1.trans hw.1.symm)
  have heN : e N = 0 := sub_eq_zero.mpr (hv.2.1.trans hw.2.1.symm)
  have he := sub_eq_zero.mpr ((hv.2.2 e he₀ heN).trans (hw.2.2 e he₀ heN).symm)
  rw [← sum_sub_distrib] at he
  have hz : ∑ i ∈ range N, (t (i+1)-t i)*(slopeAt t e i)^2 = 0 := by
    apply Eq.trans _ he
    apply sum_congr rfl
    intro i _
    simp only [intervalIntegral.integral_const,smul_eq_mul,slopeAt,e,Pi.sub_apply]
    ring
  have hzero := (sum_eq_zero_iff_of_nonneg (fun i hi =>
    mul_nonneg (sub_nonneg.mpr (ht i (mem_range.mp hi)).le) (sq_nonneg (slopeAt t e i)))).mp hz
  intro i hi
  apply sub_eq_zero.mp
  change e i = 0
  induction i with
  | zero => exact he₀
  | succ i ih =>
    have hp := (sub_pos.mpr (ht i hi)).ne'
    have h := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero i (mem_range.mpr hi))).resolve_left hp)
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hp)).trans (ih (by omega))

theorem ritz_error (ht : ∀ i, i < N → t i < t (i+1)) (h₀ : u (t 0) = 0) (hN : u (t N) = 0)
    (hc : ∀ i, i < N → ContinuousOn u (Icc (t i) (t (i+1))))
    (hd : ∀ i, i < N → ∀ x ∈ Ioo (t i) (t (i+1)), HasDerivAt u (g x) x)
    (hg : ∀ i, i < N → IntervalIntegrable g volume (t i) (t (i+1)))
    (hv : Solves N t g v) {K H : ℝ} (hk : 0 ≤ K) (hh : ∀ i, i < N → t (i+1) - t i ≤ H)
    (hl : ∀ i, i < N → ∀ y ∈ Ioo (t i) (t (i+1)), ∀ z ∈ Ioo (t i) (t (i+1)),
      |g y - g z| ≤ K*|y-z|) (i : ℕ) (hi : i < N) (x : ℝ) (hx : x ∈ Icc (t i) (t (i+1))) :
    |u x - chord (t i) (t (i+1)) (v i) (v (i+1)) x| ≤ H^2*K/8 := by
  have hu := unique ht hv (nodal ht h₀ hN hc hd hg)
  rw [hu i hi.le, hu (i+1) hi]
  apply le_trans (sharp (ht i hi) hx hk (hc i hi) (hd i hi) (hl i hi))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_pos.mpr (ht i hi)).le (hh i hi) 2) hk) (by norm_num)

end RitzPk.IntervalV5
