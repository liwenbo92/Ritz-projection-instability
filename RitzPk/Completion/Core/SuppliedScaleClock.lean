import RitzPk.Completion.Core.AvailableScaleBudgets

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.SuppliedScale
open Filter Set AvailableScales
open scoped Topology BigOperators

/-- Natural logarithmic available time. -/
def time (ell H : ℝ) : ℝ := Real.log (ell/H)

theorem recover_size {ell H : ℝ} (hell : 0<ell) (hH : 0<H) :
    ell*Real.exp (-time ell H)=H := by
  rw [time,Real.exp_neg,Real.exp_log (div_pos hell hH)]
  field_simp [hell.ne',hH.ne']

theorem time_tendsto {ell : ℝ} {H : ℕ→ℝ} (hell : 0<ell)
    (hH : ∀i,0<H i) (hfine : Tendsto H atTop (𝓝 0)) :
    Tendsto (fun i => time ell (H i)) atTop atTop := by
  have hi : Tendsto (fun i => (H i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hfine,Eventually.of_forall hH⟩)
  have hr : Tendsto (fun i => ell/H i) atTop atTop := by
    simpa only [div_eq_mul_inv] using hi.const_mul_atTop hell
  exact Real.tendsto_log_atTop.comp hr

theorem size_le_unit_of_time_nonneg {ell H : ℝ} (hell : 0<ell) (hH : 0<H)
    (ht : 0≤time ell H) : H≤ell := by
  rw [← recover_size hell hH]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hell.le).trans_eq
    (mul_one ell)

theorem logScale_eq_of_le {ell μ : ℝ} (hell : 0<ell) (hμ : 0<μ) (hsmall : μ≤ell) :
    logScale ell μ=1+Real.log (ell/μ) := by
  have hlog := Real.log_le_log hμ hsmall
  rw [logScale,Real.log_div hμ.ne' hell.ne',abs_of_nonpos (sub_nonpos.mpr hlog),
    Real.log_div hell.ne' hμ.ne']
  ring

/-- A finite prefix cannot contain times above this explicit bound. -/
def prefixBound (t : ℕ→ℝ) (N : ℕ) : ℝ :=
  1+∑i∈Finset.range N, |t i|

theorem lt_prefixBound {t : ℕ→ℝ} {N i : ℕ} (hi : i<N) :
    t i<prefixBound t N := by
  have h := Finset.single_le_sum
    (fun j (_hj : j∈Finset.range N) => abs_nonneg (t j)) (Finset.mem_range.mpr hi)
  have h' := le_abs_self (t i)
  unfold prefixBound
  linarith

theorem index_ge_of_time_ge_prefix {t : ℕ→ℝ} {N i : ℕ}
    (hi : prefixBound t N≤t i) : N ≤ i := by
  by_contra hn
  exact (not_lt_of_ge hi) (lt_prefixBound (Nat.lt_of_not_ge hn))

/-- Cofinality follows from divergence of the selected physical time,
even if useful windows reuse some original indices at early depths. -/
theorem index_tendsto_of_time {t : ℕ→ℝ} {index : ℕ→ℕ}
    (ht : Tendsto (fun j => t (index j)) atTop atTop) :
    Tendsto index atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [ht.eventually (eventually_ge_atTop (prefixBound t N))] with j hj
  exact index_ge_of_time_ge_prefix hj

def depth (t : ℝ) : ℕ := ⌊t/Real.log (2+t)⌋₊

theorem depth_le {t : ℝ} (ht : 0≤t) :
    (depth t : ℝ)≤t/Real.log (2+t) := by
  apply Nat.floor_le
  exact div_nonneg ht (Real.log_nonneg (by linarith))

theorem ratio_lt_depth_add_one (t : ℝ) :
    t/Real.log (2+t)<(depth t : ℝ)+1 := Nat.lt_floor_add_one _

theorem log_time_tendsto {t : ℕ→ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun j => Real.log (2+t j)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun j => by linarith) ht)

/-- Arbitrary fixed powers of log(2+t) are negligible compared with t.
Only the two integer exponents used below are needed. -/
theorem time_div_log_pow_tendsto {t : ℕ→ℝ} (ht : Tendsto t atTop atTop)
    (p : ℕ) : Tendsto (fun j => t j/(Real.log (2+t j))^p) atTop atTop := by
  have hlog := log_time_tendsto ht
  have hbase : Tendsto (fun j => (2+t j)/(Real.log (2+t j))^p) atTop atTop := by
    apply ((tendsto_exp_div_rpow_atTop (p : ℝ)).comp hlog).congr'
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with j hj
    dsimp only [Function.comp_apply]
    rw [Real.rpow_natCast,Real.exp_log (by linarith : 0<2+t j)]
  apply tendsto_atTop_mono' atTop _
    (hbase.const_mul_atTop (by norm_num : (0 : ℝ)<1/2))
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with j hj
  calc
    (1/2 : ℝ)*((2+t j)/(Real.log (2+t j))^p)=
        ((2+t j)/2)/(Real.log (2+t j))^p := by ring
    _ ≤ t j/(Real.log (2+t j))^p :=
      div_le_div_of_nonneg_right (by linarith)
        (pow_nonneg (Real.log_nonneg (by linarith)) _)

theorem depth_tendsto {t : ℕ→ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun j => depth (t j)) atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  simpa only [pow_one] using time_div_log_pow_tendsto ht 1

/-- The inserted depth consumes a vanishing fraction of available time. -/
theorem depth_sublinear {t : ℕ→ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun j => (depth (t j) : ℝ)/t j) atTop (𝓝 0) := by
  have hlim : Tendsto (fun j => (Real.log (2+t j))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (log_time_tendsto ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [ht.eventually (eventually_ge_atTop 1)] with j hj
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · filter_upwards [ht.eventually (eventually_ge_atTop 1)] with j hj
    have htj : 0<t j := by linarith
    have hlogj : 0<Real.log (2+t j) := Real.log_pos (by linarith)
    have h := div_le_div_of_nonneg_right (depth_le htj.le) htj.le
    convert h using 1 <;> field_simp [htj.ne',hlogj.ne']

/-- The exact inserted depths dominate every fixed logarithmic power.
The floor loses at most one generation, even on sparse scales. -/
theorem log_div_depth {t : ℕ→ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun j => Real.log (2+t j)/(depth (t j) : ℝ)) atTop (𝓝 0) := by
  have hx : Tendsto (fun j => t j/Real.log (2+t j)) atTop atTop := by
    simpa only [pow_one] using time_div_log_pow_tendsto ht 1
  have hz : Tendsto (fun j => (Real.log (2+t j))^2/t j) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (time_div_log_pow_tendsto ht 2)
  have hlim : Tendsto (fun j => 2*((Real.log (2+t j))^2/t j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [ht.eventually (eventually_ge_atTop 1)] with j hj
    exact div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  · filter_upwards [ht.eventually (eventually_ge_atTop 1),
      hx.eventually (eventually_ge_atTop 2)] with j htj hxj
    have htpos : 0<t j := by linarith
    have hlpos : 0<Real.log (2+t j) := Real.log_pos (by linarith)
    have hhalf : (t j/Real.log (2+t j))/2≤(depth (t j) : ℝ) := by
      linarith [ratio_lt_depth_add_one (t j)]
    calc
      _ ≤ Real.log (2+t j)/((t j/Real.log (2+t j))/2) :=
        div_le_div_of_nonneg_left hlpos.le
          (half_pos (div_pos htpos hlpos)) hhalf
      _ = 2*((Real.log (2+t j))^2/t j) := by
        field_simp [htpos.ne',hlpos.ne']

/-- A linear bound in available time gives weak logarithmic growth in
the ACTUAL inserted depth, without a bound in the enumeration label. -/
theorem weak_log_of_time_bound {t L : ℕ→ℝ} {C : ℝ}
    (ht : Tendsto t atTop atTop) (hC : 0<C) (hL : ∀j,1≤L j)
    (hu : ∀ᶠj in atTop,L j≤C*(2+t j)) :
    Tendsto (fun j => Real.log (L j)/(depth (t j) : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun j => (depth (t j) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (depth_tendsto ht)
  have hc : Tendsto (fun j => Real.log C/(depth (t j) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using!
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hn).const_mul (Real.log C)
  have hlim : Tendsto (fun j => Real.log C/(depth (t j) : ℝ)+
      Real.log (2+t j)/(depth (t j) : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_add] using hc.add (log_div_depth ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall (fun j =>
      div_nonneg (Real.log_nonneg (hL j)) (Nat.cast_nonneg _))
  · filter_upwards [hu,ht.eventually (eventually_ge_atTop 0)] with j huj htj
    have hlog := Real.log_le_log (zero_lt_one.trans_le (hL j)) huj
    rw [Real.log_mul hC.ne' (by positivity : (2+t j)≠0)] at hlog
    simpa only [add_div] using
      div_le_div_of_nonneg_right hlog (Nat.cast_nonneg (depth (t j)))

/-- The explicit mesh-relative lower bound follows directly from the
floor inequality and the two-sided available-time comparison. -/
theorem logarithmic_growth {t L output c γ C : ℝ}
    (ht : 0<t) (hL : t≤L) (hC : 0<C) (hu : L≤C*t)
    (hc : 0<c) (hγ : 1<γ) (hgrowth : c*γ^(depth t)≤output) :
    (c/γ)*Real.exp ((Real.log γ/C)*L/Real.log (2+L))≤output := by
  have hγpos : 0<γ := zero_lt_one.trans hγ
  have hlogγ : 0<Real.log γ := Real.log_pos hγ
  have hlt : 0<Real.log (2+t) := Real.log_pos (by linarith)
  have hlL : 0<Real.log (2+L) := Real.log_pos (by linarith)
  have hden : Real.log (2+t)≤Real.log (2+L) :=
    Real.log_le_log (by linarith) (by linarith)
  have hratio : L/Real.log (2+L)≤C*(t/Real.log (2+t)) := by
    calc
      _ ≤ (C*t)/Real.log (2+L) := div_le_div_of_nonneg_right hu hlL.le
      _ ≤ (C*t)/Real.log (2+t) :=
        div_le_div_of_nonneg_left (mul_pos hC ht).le hlt hden
      _ = _ := by ring
  have hpaid : (Real.log γ/C)*L/Real.log (2+L)≤
      Real.log γ*((depth t : ℝ)+1) := by
    have hmul := mul_le_mul_of_nonneg_left hratio (div_pos hlogγ hC).le
    have hfloor := mul_le_mul_of_nonneg_left (ratio_lt_depth_add_one t).le hlogγ.le
    have heq : (Real.log γ/C)*(C*(t/Real.log (2+t)))=
        Real.log γ*(t/Real.log (2+t)) := by field_simp [hC.ne']
    rw [heq] at hmul
    rw [mul_div_assoc]
    exact hmul.trans hfloor
  have hexp := Real.exp_le_exp.mpr hpaid
  have hr : Real.exp (Real.log γ*((depth t : ℝ)+1))=γ^(depth t)*γ := by
    rw [mul_add,mul_one,Real.exp_add,mul_comm (Real.log γ),Real.exp_nat_mul,
      Real.exp_log hγpos]
  rw [hr] at hexp
  calc
    _ ≤ (c/γ)*(γ^(depth t)*γ) :=
      mul_le_mul_of_nonneg_left hexp (div_pos hc hγpos).le
    _ = c*γ^(depth t) := by field_simp [hγpos.ne']
    _ ≤ output := hgrowth

end RitzPk.Completion.SuppliedScale
