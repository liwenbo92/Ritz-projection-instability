import RitzPk.IntervalV8Primitive
noncomputable section
set_option autoImplicit false
namespace RitzPk.IntervalV8
open MeasureTheory Set Filter
open scoped ContDiff
variable {a b : ℝ} {g w φ : ℝ → ℝ}

theorem weak_zero (hab : a < b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      (∫ x in a..b, g x * ψ x) = 0) :
    ∀ᵐ x, x ∈ Icc a b → g x = 0 := by
  rw [← ae_restrict_iff' measurableSet_Icc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc,ae_restrict_iff' measurableSet_Ioo]
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hg).locallyIntegrableOn
  intro ψ hψ _ hs
  simp only [smul_eq_mul,mul_comm (ψ _)]
  have hz := h ψ hψ hs
  rw [intervalIntegral.integral_of_le hab.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => mul_eq_zero_of_right (g x)
      (image_eq_zero_of_notMem_tsupport (fun hh => hx (Ioo_subset_Ioc_self (hs hh)))))] at hz
  exact hz

theorem weak_constant (hab : a < b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      (∫ x in a..b, g x * deriv ψ x) = 0) :
    ∃ c : ℝ, ∀ᵐ x, x ∈ Icc a b → g x = c := by
  by_cases ht : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Ioo a b ∧ (∫ x in a..b, ψ x) ≠ 0
  · obtain ⟨ψ,hψ,hs,hn⟩ := ht
    let c := (∫ x in a..b, g x * ψ x) / (∫ x in a..b, ψ x)
    refine ⟨c,?_⟩
    suffices hz : ∀ᵐ x, x ∈ Icc a b → g x - c = 0 by simpa only [sub_eq_zero] using hz
    apply weak_zero hab (hg.sub (intervalIntegrable_const (c := c)))
    intro f hf hsf
    let t := (∫ x in a..b, f x) / (∫ x in a..b, ψ x)
    let z := fun x => f x - t * ψ x
    have hd : ContDiff ℝ ∞ z := hf.sub (contDiff_const.mul hψ)
    have hz : prim a z b = 0 := by
      unfold prim z
      rw [intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _)
        ((hψ.continuous.intervalIntegrable a b).const_mul t),
        intervalIntegral.integral_const_mul,show t = _ / _ from rfl,div_mul_cancel₀ _ hn,sub_self]
    have hs' : tsupport z ⊆ Ioo a b := (tsupport_sub _ _).trans
      (union_subset hsf (tsupport_mul_subset_right.trans hs))
    obtain ⟨hp,he⟩ := smooth_prim a hd
    have he' := h _ hp (prim_support hab hd.continuous hs' hz)
    rw [he] at he'
    have hi := hg.mul_continuousOn hf.continuous.continuousOn
    have hj := hg.mul_continuousOn hψ.continuous.continuousOn
    simp only [z,mul_sub,mul_left_comm (g _) t] at he'
    rw [intervalIntegral.integral_sub hi (hj.const_mul t),
      intervalIntegral.integral_const_mul] at he'
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub hi ((hf.continuous.intervalIntegrable a b).const_mul c),
      intervalIntegral.integral_const_mul,sub_eq_zero.mp he']
    unfold t c
    ring
  · push Not at ht
    have he := weak_zero hab (intervalIntegrable_const (c := (1 : ℝ)))
      (fun ψ hψ hs => by simpa using ht ψ hψ hs)
    exact ⟨0,he.mono fun _ hx hy => (one_ne_zero (hx hy)).elim⟩

end RitzPk.IntervalV8
