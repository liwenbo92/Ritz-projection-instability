import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# A spectral proof of exponential decay without Jordan normal form

For a complex Banach-algebra element whose whole spectrum lies in the
open left half-plane, a sufficiently small affine Euler step has spectral
radius less than one.  Gelfand's power estimate then bounds its exponential
series.  The exact identity

  exp(t A) = exp((t / tau) (1 + tau A)) exp(-(t / tau) 1)

gives exponential decay for every nonnegative real time.  No normality,
diagonalizability, or uniformity across a family of generators is assumed.
All the constants are allowed to depend on the particular generator.

This is a proof-path replacement for the Jordan-block step of the
inherited planar stability argument.  It uses the existing Mathlib
Gelfand formula and exponential series instead of reimplementing either.
-/
noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.Completion
open Filter

/-- Growth radius in any normed ring, defined using roots of the actual power norms. -/
def gelfandRadius {A : Type*} [NormedRing A] (a : A) : ℝ :=
  (limsup (fun n : ℕ => ENNReal.ofReal (‖a^n‖ ^ (1 / n : ℝ))) atTop).toReal

theorem ofReal_gelfandRadius {A : Type*} [NormedRing A] (a : A) :
    ENNReal.ofReal (gelfandRadius a) =
      limsup (fun n : ℕ => ENNReal.ofReal (‖a^n‖ ^ (1 / n : ℝ))) atTop := by
  apply ENNReal.ofReal_toReal
  have hb : limsup (fun n : ℕ => ENNReal.ofReal (‖a^n‖ ^ (1 / n : ℝ))) atTop ≤
      ENNReal.ofReal ‖a‖ := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply ENNReal.ofReal_le_ofReal
    rw [one_div]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_pow_le' a hn) (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne')
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

/-- The Gelfand formula identifies this radius with the complex spectral radius. -/
theorem spectralRadius_eq_gelfandRadius {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) :
    spectralRadius ℂ a = ENNReal.ofReal (gelfandRadius a) := by
  rw [ofReal_gelfandRadius]
  exact (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).limsup_eq.symm

/-- A rate strictly above the growth radius bounds all powers.
The finite prefix contributes to the constant, including the zeroth power. -/
theorem norm_pow_le_mul_pow_of_gelfandRadius_lt {A : Type*} [NormedRing A] (a : A)
    {r : ℝ} (hr : gelfandRadius a < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a^n‖ ≤ C*r^n := by
  have hr0 : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  have h := (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hr
  rw [ofReal_gelfandRadius] at h
  have he : ∀ᶠ n : ℕ in atTop, ‖a^n‖ ≤ r^n := by
    filter_upwards [eventually_lt_of_limsup_lt h, eventually_gt_atTop 0] with n hn hn0
    have hm := (ENNReal.ofReal_lt_ofReal_iff hr0).mp hn
    rw [one_div] at hm
    exact (Real.rpow_inv_natCast_pow (norm_nonneg (a^n)) hn0.ne').symm.trans_le
      (pow_le_pow_left₀ (by positivity) hm.le n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let C := 1 + ∑ i ∈ Finset.range N, ‖a^i‖ / r^i
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro n
  by_cases h : N ≤ n
  · exact (hN n h).trans (le_mul_of_one_le_left (by positivity) hC)
  · apply (div_le_iff₀ (pow_pos hr0 n)).mp
    exact (Finset.single_le_sum (f := fun i => ‖a^i‖ / r^i) (by intros; positivity)
      (Finset.mem_range.mpr (Nat.lt_of_not_ge h))).trans (le_add_of_nonneg_left zero_le_one)

end RitzPk.Completion

namespace RitzPk.Completion.Hurwitz

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- A geometric bound on all powers gives the corresponding bound on
the genuine algebra exponential, by summing its norm majorant. -/
theorem norm_exp_smul_le_of_power_bound (B : A) (C r : ℝ)
    (hpow : ∀ n : ℕ, ‖B^n‖ ≤ C*r^n) (s : ℝ) (hs : 0 ≤ s) :
    ‖NormedSpace.exp ((s : ℂ) • B)‖ ≤ C*Real.exp (s*r) := by
  have hseries := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((s : ℂ) • B)
  have hmajorant : HasSum
      (fun n : ℕ => C*((n.factorial : ℝ)⁻¹*(s*r)^n)) (C*Real.exp (s*r)) := by
    simpa only [smul_eq_mul,← Real.exp_eq_exp_ℝ] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s*r)).mul_left C
  apply hseries.norm_le_of_bounded hmajorant
  intro n
  have hnorm : ‖(n.factorial : ℂ)⁻¹ • ((s : ℂ) • B)^n‖ =
      (n.factorial : ℝ)⁻¹*(s^n*‖B^n‖) := by
    rw [smul_pow,norm_smul,norm_smul,norm_inv,Complex.norm_natCast,
      norm_pow,Complex.norm_of_nonneg hs]
  rw [hnorm]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹*(s^n*(C*r^n)) := by
      gcongr
      exact hpow n
    _ = C*((n.factorial : ℝ)⁻¹*(s*r)^n) := by rw [mul_pow]; ring

variable [Nontrivial A]

/-- Compactness of the complete spectrum supplies a strictly negative
real-part margin for this one generator. -/
theorem exists_spectral_margin (a : A)
    (ha : ∀ z ∈ spectrum ℂ a, z.re < 0) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ z ∈ spectrum ℂ a, z.re ≤ -delta := by
  obtain ⟨z,hz,hmax⟩ := (spectrum.isCompact (𝕜 := ℂ) a).exists_isMaxOn
    (spectrum.nonempty a) Complex.continuous_re.continuousOn
  refine ⟨-z.re,neg_pos.mpr (ha z hz),?_⟩
  intro w hw
  rw [neg_neg]
  exact hmax hw

theorem spectrum_euler_step (a : A) (tau : ℝ) :
    spectrum ℂ (1+(tau : ℂ) • a)=
      (fun z : ℂ => 1+(tau : ℂ)*z) '' spectrum ℂ a := by
  have h := spectrum.map_polynomial_aeval a
    (Polynomial.C (1 : ℂ)+Polynomial.C (tau : ℂ)*Polynomial.X)
  rw [Polynomial.aeval_add, Polynomial.aeval_mul, Polynomial.aeval_C,
    Polynomial.aeval_C, Polynomial.aeval_X, map_one] at h
  rw [Algebra.smul_def, h]
  congr 1
  funext z
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, Polynomial.eval_X]

/-- An explicit sufficiently small positive Euler step has Gelfand
radius strictly below one.  The estimate is on the whole spectrum. -/
theorem exists_euler_step_gelfandRadius_lt_one (a : A)
    (ha : ∀ z ∈ spectrum ℂ a, z.re < 0) :
    ∃ tau : ℝ, 0 < tau ∧ gelfandRadius (1+(tau : ℂ) • a) < 1 := by
  obtain ⟨delta,hdelta,hmargin⟩ := exists_spectral_margin a ha
  let tau : ℝ := delta/((‖a‖ * ‖(1:A)‖)^2+1)
  have hdenom : 0 < (‖a‖ * ‖(1:A)‖)^2+1 := by positivity
  have htau : 0 < tau := div_pos hdelta hdenom
  have htau_eq : tau*((‖a‖ * ‖(1:A)‖)^2+1)=delta := by
    exact div_mul_cancel₀ delta hdenom.ne'
  have htau_gap : tau*(‖a‖ * ‖(1:A)‖)^2 < delta := by nlinarith
  have hunit (z : ℂ) (hz : z ∈ spectrum ℂ a) : ‖1+(tau : ℂ)*z‖ < 1 := by
    have hn := spectrum.norm_le_norm_mul_of_mem hz
    have hn2 : ‖z‖^2 ≤ (‖a‖ * ‖(1:A)‖)^2 :=
      (sq_le_sq₀ (norm_nonneg z) (mul_nonneg (norm_nonneg a) (norm_nonneg (1:A)))).mpr hn
    have hre := mul_le_mul_of_nonneg_left (hmargin z hz)
      (show 0 ≤ 2*tau by positivity)
    have hn2' := mul_le_mul_of_nonneg_left hn2 (sq_nonneg tau)
    have hgap := mul_lt_mul_of_pos_left htau_gap htau
    have hpositive : 0 < tau*delta := mul_pos htau hdelta
    have hid : ‖1+(tau : ℂ)*z‖^2 =
        1+2*tau*z.re+tau^2*‖z‖^2 := by
      rw [Complex.sq_norm,Complex.sq_norm]
      simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,
        Complex.ofReal_re,Complex.ofReal_im]
      ring
    apply (sq_lt_sq₀ (norm_nonneg (1+(tau : ℂ)*z)) (by norm_num : (0:ℝ) ≤ 1)).mp
    nlinarith
  have hspec : spectralRadius ℂ (1+(tau : ℂ) • a) < 1 := by
    apply spectrum.spectralRadius_lt_of_forall_lt _ (r := (1 : ℝ≥0))
    intro w hw
    rw [spectrum_euler_step] at hw
    obtain ⟨z,hz,rfl⟩ := hw
    exact NNReal.coe_lt_one.mp (hunit z hz)
  refine ⟨tau,htau,?_⟩
  rw [spectralRadius_eq_gelfandRadius] at hspec
  exact ENNReal.ofReal_lt_one.mp hspec

variable [NormOneClass A]

/-- The central negative real exponential retains its exact scalar
decay; replacing it by `exp ‖-s‖` would lose the argument. -/
theorem norm_exp_real_smul_one (s : ℝ) :
    ‖NormedSpace.exp ((s : ℂ) • (1 : A))‖=Real.exp s := by
  have hscalar : NormedSpace.exp ((s : ℂ) • (1 : A))=
      NormedSpace.exp (s : ℂ) • (1 : A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := A) (s : ℂ)).symm
  rw [hscalar,norm_smul,norm_one,mul_one,← Complex.exp_eq_exp_ℂ,
    Complex.norm_exp_ofReal]

/-- Hurwitz stability implies an operator-norm exponential envelope.
Gelfand's estimate handles arbitrary nonnormal and generalized modes. -/
theorem exists_exponential_envelope (a : A)
    (ha : ∀ z ∈ spectrum ℂ a, z.re < 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • a)‖ ≤ C*Real.exp (-c*t) := by
  obtain ⟨tau,htau,hstep⟩ := exists_euler_step_gelfandRadius_lt_one a ha
  obtain ⟨r,hr0,hr1⟩ := exists_between hstep
  let B : A := 1+(tau : ℂ) • a
  obtain ⟨C,hC,hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B hr0
  refine ⟨C,(1-r)/tau,hC,div_pos (sub_pos.mpr hr1) htau,?_⟩
  intro t ht
  let s : ℝ := t/tau
  have hs : 0 ≤ s := div_nonneg ht htau.le
  have htime : (s : ℂ)*(tau : ℂ)=(t : ℂ) := by
    dsimp [s]
    exact_mod_cast (div_mul_cancel₀ t htau.ne')
  have harg : (t : ℂ) • a=(s : ℂ) • B+((-s : ℝ) : ℂ) • (1 : A) := by
    unfold B
    rw [smul_add,smul_smul,htime,Complex.ofReal_neg,neg_smul]
    abel
  have hcomm : Commute ((s : ℂ) • B) (((-s : ℝ) : ℂ) • (1 : A)) := by
    change ((s : ℂ) • B)*(((-s : ℝ) : ℂ) • (1 : A))=
      (((-s : ℝ) : ℂ) • (1 : A))*((s : ℂ) • B)
    simp only [smul_mul_assoc,mul_smul_comm,mul_one,one_mul,smul_smul]
    congr 1
    ring
  calc
    _ = ‖NormedSpace.exp ((s : ℂ) • B)*
        NormedSpace.exp (((-s : ℝ) : ℂ) • (1 : A))‖ := by
      letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      rw [harg,NormedSpace.exp_add_of_commute hcomm]
    _ ≤ ‖NormedSpace.exp ((s : ℂ) • B)‖*
        ‖NormedSpace.exp (((-s : ℝ) : ℂ) • (1 : A))‖ := norm_mul_le _ _
    _ ≤ (C*Real.exp (s*r))*Real.exp (-s) := by
      rw [norm_exp_real_smul_one]
      exact mul_le_mul_of_nonneg_right
        (norm_exp_smul_le_of_power_bound B C r hpow s hs) (Real.exp_pos _).le
    _ = C*Real.exp (-((1-r)/tau)*t) := by
      rw [mul_assoc,← Real.exp_add]
      congr 1
      congr 1
      dsimp [s]
      simp only [div_eq_mul_inv]
      ring

end RitzPk.Completion.Hurwitz
