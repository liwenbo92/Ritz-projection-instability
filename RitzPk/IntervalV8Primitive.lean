import RitzPk.IntervalV5Ritz
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
noncomputable section
set_option autoImplicit false
namespace RitzPk.IntervalV8
open MeasureTheory Set Filter
open scoped ContDiff
variable {a b : ℝ} {g w φ : ℝ → ℝ}

def prim (a : ℝ) (g : ℝ → ℝ) (x : ℝ) := ∫ t in a..x, g t

theorem parts (hg : IntervalIntegrable g volume a b) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x in a..b, prim a g x * deriv φ x) =
      prim a g b * φ b - ∫ x in a..b, g x * φ x := by
  have hp : AbsolutelyContinuousOnInterval (prim a g) a b :=
    hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hq : AbsolutelyContinuousOnInterval φ a b :=
    (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn.absolutelyContinuousOnInterval
  rw [hp.integral_mul_deriv_eq_deriv_mul hq, show prim a g a = 0 by simp [prim],
    zero_mul,sub_zero]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hg.ae_hasDerivAt_integral] with x hx h
  rw [show deriv (prim a g) x = g x from
    (hx (uIoc_subset_uIcc h) a left_mem_uIcc).deriv]

theorem smooth_prim (a : ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (prim a φ) ∧ deriv (prim a φ) = φ := by
  have hd : ∀ x, HasDerivAt (prim a φ) (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable a x)
      hφ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hφ.continuous.continuousAt
  have he := funext (fun x => (hd x).deriv)
  exact ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, he.symm ▸ hφ⟩,he⟩

theorem prim_support (hab : a < b) (hφ : Continuous φ) (hs : tsupport φ ⊆ Ioo a b)
    (hz : prim a φ b = 0) : tsupport (prim a φ) ⊆ Ioo a b := by
  let s := insert ((a+b)/2) (tsupport φ)
  have hi : s ⊆ Ioo a b := insert_subset (by constructor <;> linarith) hs
  have hc : IsCompact s :=
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ)
      (hs.trans Ioo_subset_Icc_self)).insert _
  have hn : s.Nonempty := ⟨_,mem_insert _ _⟩
  obtain ⟨l,hl⟩ := hc.exists_isLeast hn
  obtain ⟨r,hr⟩ := hc.exists_isGreatest hn
  have ha := (hi hl.1).1
  have hb := (hi hr.1).2
  apply Subset.trans _ (Icc_subset_Ioo ha hb)
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change prim a φ x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    unfold prim
    calc
      _ = ∫ _t in a..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact image_eq_zero_of_notMem_tsupport (fun he =>
          (lt_irrefl l) ((hl.2 (mem_insert_of_mem _ he)).trans_lt
            (hy.2.trans_lt (max_lt ha h))))
      _ = 0 := by simp
  · by_contra! h
    apply hx
    have he : (∫ t in b..x, φ t) = 0 := by
      calc
        _ = ∫ _t in b..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          exact image_eq_zero_of_notMem_tsupport (fun he =>
            (not_lt_of_ge (hr.2 (mem_insert_of_mem _ he))) ((lt_min hb h).trans_le hy.1))
        _ = 0 := by simp
    unfold prim at *
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable a b) (hφ.intervalIntegrable b x),hz,he,add_zero]

end RitzPk.IntervalV8
