import RitzPk.Completion.Public.SuppliedScheduleBounds

/-!
# Actual-depth logarithmic and power consequences

The source depth remains the literal enumeration depth or public index.
The near-log clock is fixed before grading. Its L/log(2+L) comparison is
proved by the two elementary cases L<=n and n<=L, without imposing a
positive power-of-minimum conclusion on the grading-independent branch.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedFamily
open Set Filter
open RitzMain.Analysis.ScaleSelection
open scoped Classical Topology

/-- The actual depth may skip or repeat; only its cofinality is needed. -/
theorem log_shifted_depth_div (n : ℕ→ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => Real.log (n j+2 : ℝ)/(n j : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => (n j : ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [Function.comp_apply]; linarith)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1
    (by norm_num : (1 : ℝ)≠0)).comp ht
  convert h using 1 <;> simp only [Function.comp_apply,pow_one,one_mul]
  funext j
  congr 1
  ring

/-- A quadratic envelope is used only to compare log(log-size) with
source depth, never as a geometric mesh-size claim. -/
theorem polynomial_log_envelope_weak {n : ℕ→ℕ} {L : ℕ→ℝ} {K : ℝ}
    (hn : Tendsto n atTop atTop) (hK : 0<K) (hL : ∀ j,1≤L j)
    (hbound : ∀ j,L j≤K*(n j+2 : ℝ)^2) :
    Tendsto (fun j => Real.log (L j)/(n j : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun j => (n j : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)
  have hc : Tendsto (fun j => Real.log K/(n j : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hinv.const_mul (Real.log K)
  have hl := log_shifted_depth_div n hn
  have hlim : Tendsto (fun j => Real.log K/(n j : ℝ)+
      2*(Real.log (n j+2 : ℝ)/(n j : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using hc.add (hl.const_mul 2)
  apply squeeze_zero (fun j => div_nonneg (Real.log_nonneg (hL j)) (Nat.cast_nonneg _))
    (fun j => ?_) hlim
  have hlog := Real.log_le_log (zero_lt_one.trans_le (hL j)) (hbound j)
  rw [Real.log_mul hK.ne' (pow_pos (by positivity : 0<(n j+2 : ℝ)) 2).ne',
    Real.log_pow] at hlog
  have hh := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg (n j))
  exact hh.trans_eq (by push_cast; ring)

/-- Every nonnegative logarithmic power is defeated on this same
possibly nonuniform enumeration. No relabeling by depth is performed. -/
theorem log_powers_of_linear_depth
    {n : ℕ→ℕ} {L output : ℕ→ℝ} {K c γ : ℝ}
    (hn : Tendsto n atTop atTop) (hK : 0<K) (hc : 0<c) (hγ : 1<γ)
    (hL : ∀ j,1≤L j) (hlog : ∀ j,L j≤K*(1+(n j : ℝ)))
    (hgrowth : ∀ j,c*γ^(n j)≤output j) :
    ∀ p : ℝ, 0≤p → Tendsto (fun j => output j/(L j)^p) atTop atTop := by
  apply AvailableScales.all_log_powers_of_weak_log hc hγ hn hL
    (polynomial_log_envelope_weak hn hK hL ?_) hgrowth
  intro j
  exact (hlog j).trans (mul_le_mul_of_nonneg_left
    (by nlinarith [(Nat.cast_nonneg (n j) : (0 : ℝ) ≤ n j)] : 1+(n j : ℝ)≤(n j+2 : ℝ)^2) hK.le)

/-- A linear logarithmic bound gives an actual positive power lower
bound in ell divided by the ACTUAL minimum at every positive depth. -/
theorem actual_power_from_linear_log {ell μ output c γ K : ℝ} {n : ℕ}
    (hell : 0<ell) (hμ : 0<μ) (hc : 0<c) (hγ : 1<γ) (hK : 0<K) (hn : 1≤n)
    (hlog : logScale ell μ≤K*(1+(n : ℝ)))
    (hgrowth : c*γ^n≤output) :
    c*(ell/μ)^(Real.log γ/(2*K))≤output := by
  have he : 0<Real.log γ/(2*K) := div_pos (Real.log_pos hγ) (by positivity)
  have hratio : Real.log (ell/μ)≤logScale ell μ := by
    rw [Real.log_div hell.ne' hμ.ne',logScale,Real.log_div hμ.ne' hell.ne']
    have h := neg_le_abs (Real.log μ-Real.log ell)
    linarith
  have hnn : (1 : ℝ)≤n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_left (hratio.trans hlog) he.le
  have hcoeff : (Real.log γ/(2*K))*(K*(1+(n : ℝ)))≤(n : ℝ)*Real.log γ := by
    have hh : (Real.log γ/(2*K))*(K*(1+(n : ℝ)))=(Real.log γ/2)*(1+(n : ℝ)) := by
      field_simp [hK.ne']
    rw [hh]
    nlinarith [Real.log_pos hγ]
  have hexp : Real.log (ell/μ)*(Real.log γ/(2*K))≤(n : ℝ)*Real.log γ := by
    nlinarith [hmul,hcoeff]
  have hb := Real.exp_le_exp.mpr hexp
  rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans hγ)] at hb
  rw [Real.rpow_def_of_pos (div_pos hell hμ)]
  exact (mul_le_mul_of_nonneg_left hb hc.le).trans hgrowth

/-- The near-log ceiling is controlled at its literal positive depth.
The selected constant is independent of any later grading request. -/
theorem exists_nearlog_actual_log_bound {α τ : ℝ}
    (hα : 0<α) (hα1 : α≤1) (hτ : 0<τ) (hτ1 : τ<1)
    (offset : ℕ) (E : ℝ) (hE : 1≤E) :
    ∃ K : ℝ, 0<K ∧ ∀ (n : ℕ), 1≤n → ∀ ell μ : ℝ, 0<ell → μ≤ell →
      (α*ell)*dyadic (gradingIndependentLevel offset E n)*τ^n≤μ →
      logScale ell μ≤K*(n : ℝ)*Real.log (n+2 : ℝ) := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hloga : 0≤Real.log (1/α) :=
    Real.log_nonneg ((le_div_iff₀ hα).mpr (by simpa using hα1))
  have hlogτ : 0≤Real.log (1/τ) :=
    Real.log_nonneg ((le_div_iff₀ hτ).mpr (by simpa using hτ1.le))
  let A₀ : ℝ := 1+Real.log (1/α)+((offset : ℝ)+1)*Real.log 2
  let A₁ : ℝ := E*Real.log 2+Real.log (1/τ)
  let K : ℝ := (A₀+A₁)/Real.log 2+1
  have hA₀ : 0<A₀ := by dsimp only [A₀]; positivity
  have hA₁ : 0≤A₁ := add_nonneg (mul_nonneg (zero_le_one.trans hE) hlog2.le) hlogτ
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro n hn ell μ hell hsmall hmin
  have hn1 : (1 : ℝ)≤n := by exact_mod_cast hn
  have hlogn : Real.log 2≤Real.log (n+2 : ℝ) :=
    Real.log_le_log (by norm_num) (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hlevel : (gradingIndependentLevel offset E n : ℝ)≤
      (offset : ℝ)+(n : ℝ)*(E+Real.log (n+2 : ℝ)/Real.log 2)+1 := by
    have hnonneg : 0≤(n : ℝ)*(E+Real.log (n+2 : ℝ)/Real.log 2) :=
      mul_nonneg (Nat.cast_nonneg n) (add_nonneg (zero_le_one.trans hE)
        (div_nonneg (hlog2.le.trans hlogn) hlog2.le))
    have hc := (Nat.ceil_lt_add_one hnonneg).le
    simp only [gradingIndependentLevel,Nat.cast_add]
    linarith
  have hmin' : α*dyadic (gradingIndependentLevel offset E n)*τ^n≤μ/ell := by
    apply (le_div_iff₀ hell).mpr
    exact le_trans (le_of_eq (by ring)) hmin
  have hraw := log_diameter_bound (gradingIndependentLevel offset E n) n hα hτ
    ((div_le_one hell).mpr hsmall) hmin'
  have hraw' : logScale ell μ≤A₀+A₁*(n : ℝ)+(n : ℝ)*Real.log (n+2 : ℝ) := by
    have hlev := mul_le_mul_of_nonneg_right hlevel hlog2.le
    have hcancel : ((offset : ℝ)+(n : ℝ)*(E+Real.log (n+2 : ℝ)/Real.log 2)+1)*Real.log 2=
        ((offset : ℝ)+1)*Real.log 2+E*Real.log 2*(n : ℝ)+(n : ℝ)*Real.log (n+2 : ℝ) := by
      field_simp [hlog2.ne']
      ring
    rw [hcancel] at hlev
    change 1+|Real.log (μ/ell)|≤_
    dsimp only [A₀,A₁]
    nlinarith
  have hsum : A₀+A₁*(n : ℝ)≤((A₀+A₁)/Real.log 2)*(n : ℝ)*Real.log (n+2 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogn
      (mul_nonneg (div_nonneg (add_nonneg hA₀.le hA₁) hlog2.le) (Nat.cast_nonneg n))
    have heq : ((A₀+A₁)/Real.log 2)*(n : ℝ)*Real.log 2=(A₀+A₁)*(n : ℝ) := by
      field_simp [hlog2.ne']
    rw [heq] at hmul
    nlinarith [mul_le_mul_of_nonneg_left hn1 hA₀.le]
  dsimp only [K]
  nlinarith [hraw',hsum]

/-- No inversion of an asymptotic equivalence is needed. Split at the
actual depth n and compare the positive logarithmic denominators. -/
theorem nearlog_inverse_bound {n L K : ℝ} (hn : 1≤n) (hL : 1≤L) (hK : 0<K)
    (hbound : L≤K*n*Real.log (n+2)) :
    L/Real.log (2+L)≤ max K (1/Real.log 3)*n := by
  have hlog3 : 0<Real.log 3 := Real.log_pos (by norm_num)
  have hden : 0<Real.log (2+L) := Real.log_pos (by linarith)
  by_cases hcase : n≤L
  · have hlog : Real.log (n+2)≤Real.log (2+L) :=
      Real.log_le_log (by linarith) (by linarith)
    apply (div_le_iff₀ hden).mpr
    exact hbound.trans ((mul_le_mul_of_nonneg_left hlog
      (mul_nonneg hK.le (by linarith))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hden.le))
  · have hsmall : L≤n := (lt_of_not_ge hcase).le
    have hlog : Real.log 3≤Real.log (2+L) :=
      Real.log_le_log (by norm_num) (by linarith)
    calc
      L/Real.log (2+L)≤n/Real.log 3 :=
        (div_le_div_of_nonneg_right hsmall hden.le).trans
          (div_le_div_of_nonneg_left (by linarith) hlog3 hlog)
      _=(1/Real.log 3)*n := by ring
      _≤ max K (1/Real.log 3)*n := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

theorem log_powers_of_nearlog_depth
    {n : ℕ→ℕ} {L output : ℕ→ℝ} {K c γ : ℝ}
    (hn : Tendsto n atTop atTop) (hK : 0<K) (hc : 0<c) (hγ : 1<γ)
    (hL : ∀ j,1≤L j) (hlog : ∀ j,L j≤K*(n j : ℝ)*Real.log (n j+2 : ℝ))
    (hgrowth : ∀ j,c*γ^(n j)≤output j) :
    ∀ p : ℝ, 0≤p → Tendsto (fun j => output j/(L j)^p) atTop atTop := by
  apply AvailableScales.all_log_powers_of_weak_log hc hγ hn hL
    (polynomial_log_envelope_weak hn hK hL ?_) hgrowth
  intro j
  have hlogn : Real.log (n j+2 : ℝ)≤(n j+2 : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hpoly : (n j : ℝ)*Real.log (n j+2 : ℝ)≤(n j+2 : ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg (n j)),(Nat.cast_nonneg (n j) : (0 : ℝ) ≤ n j)]
  exact (hlog j).trans (by convert mul_le_mul_of_nonneg_left hpoly hK.le using 1 <;> ring)

/-- Actual L/log(2+L) growth, with positive constants on the same family. -/
theorem actual_nearlog_growth {n : ℕ} {L output c γ K : ℝ}
    (hn : 1≤n) (hL : 1≤L) (hK : 0<K) (hc : 0<c) (hγ : 1<γ)
    (hlog : L≤K*(n : ℝ)*Real.log (n+2 : ℝ)) (hgrowth : c*γ^n≤output) :
    c*Real.exp ((Real.log γ/max K (1/Real.log 3))*L/Real.log (2+L))≤output := by
  let D : ℝ := max K (1/Real.log 3)
  have hD : 0<D := hK.trans_le (le_max_left _ _)
  have hb := nearlog_inverse_bound (by exact_mod_cast hn) hL hK hlog
  have hmul := mul_le_mul_of_nonneg_left hb (div_pos (Real.log_pos hγ) hD).le
  have he : (Real.log γ/D)*(D*(n : ℝ))=(n : ℝ)*Real.log γ := by
    field_simp [hD.ne']
  have hexp : (Real.log γ/D)*L/Real.log (2+L)≤(n : ℝ)*Real.log γ := by
    rw [mul_div_assoc]
    exact hmul.trans_eq he
  have ht := Real.exp_le_exp.mpr hexp
  rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans hγ)] at ht
  exact (mul_le_mul_of_nonneg_left ht hc.le).trans hgrowth

end RitzPk.Completion.Public.SuppliedFamily
