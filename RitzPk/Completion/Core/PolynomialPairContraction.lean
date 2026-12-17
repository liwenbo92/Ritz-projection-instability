import RitzPk.Polynomial.DerivativeDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Compact directional contraction for a genuine complex pair

A scalar complex directional field is used on the compact product of the
actual closed parent and the real closed unit ball of directions. This
avoids any incorrect use of the maximum norm on a product of two real
Hilbert spaces: complex scalar multiplication has its exact complex norm.
The conclusion is obtained from the attained maximum and the literal
absolute-weight budget. No eigenvalue normality or real phase is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Metric
open scoped BigOperators

variable {d k : ℕ}

/-- The compact maximum step, independent of harmonicity and independent
of a finite-element discretization. The supplied identity is the actual
pointwise derivative identity to be proved by the harmonic boundary step. -/
theorem compact_directional_eigenfield_zero
    {I : Type*} [Fintype I]
    (K : Set (E d)) (hK : IsCompact K) (hne : K.Nonempty)
    (F : I → E d → E d) (hF : ∀ i, MapsTo (F i) K K)
    (R : I → E d ≃ₗᵢ[ℝ] E d) (a : I → ℝ)
    (budget : (∑ i, |a i|) ≤ 1)
    (f : E d → E d → ℂ) (hf : Continuous (Function.uncurry f))
    (z : ℂ) (hz : 1 < ‖z‖)
    (identity : ∀ x ∈ K, ∀ v, ‖v‖ ≤ 1 →
      z*f x v = ∑ i, (a i : ℂ)*f (F i x) (R i v)) :
    ∀ x ∈ K, ∀ v, ‖v‖ ≤ 1 → f x v = 0 := by
  classical
  let L : Set (E d × E d) := K ×ˢ closedBall (0 : E d) 1
  have hL : IsCompact L := hK.prod (isCompact_closedBall (0 : E d) 1)
  have hLne : L.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨(x, 0), hx, by simp⟩
  obtain ⟨w, hw, hmax⟩ := hL.exists_isMaxOn hLne hf.norm.continuousOn
  have hv : ‖w.2‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hw.2
  have hbound (i : I) : ‖f (F i w.1) (R i w.2)‖ ≤ ‖f w.1 w.2‖ := by
    refine hmax (show (F i w.1, R i w.2) ∈ L from ?_)
    exact ⟨hF i hw.1, by simpa only [mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map] using hv⟩
  have hcontract : ‖z‖*‖f w.1 w.2‖ ≤ ‖f w.1 w.2‖ := by
    calc
      ‖z‖*‖f w.1 w.2‖ = ‖z*f w.1 w.2‖ := (norm_mul _ _).symm
      _ = ‖∑ i, (a i : ℂ)*f (F i w.1) (R i w.2)‖ := by
        rw [identity w.1 hw.1 w.2 hv]
      _ ≤ ∑ i, ‖(a i : ℂ)*f (F i w.1) (R i w.2)‖ := norm_sum_le _ _
      _ = ∑ i, |a i| * ‖f (F i w.1) (R i w.2)‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i, |a i| * ‖f w.1 w.2‖ :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg _))
      _ = (∑ i, |a i|)*‖f w.1 w.2‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1*‖f w.1 w.2‖ := mul_le_mul_of_nonneg_right budget (norm_nonneg _)
      _ = ‖f w.1 w.2‖ := one_mul _
  have hzero : ‖f w.1 w.2‖ = 0 := by
    have hn := norm_nonneg (f w.1 w.2)
    nlinarith
  intro x hx v hv
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  calc
    ‖f x v‖ ≤ ‖f w.1 w.2‖ := hmax (show (x, v) ∈ L from ⟨hx, by
      simpa only [mem_closedBall, dist_zero_right] using hv⟩)
    _ = 0 := hzero

/-- Complex directional derivative of the two actual real polynomials. -/
def polynomialPairDirectional (P Q : totalDegreeSpace d k) (x v : E d) : ℂ :=
  Complex.equivRealProdCLM.symm (directional v P.val x, directional v Q.val x)

@[simp] theorem polynomialPairDirectional_re (P Q : totalDegreeSpace d k) (x v : E d) :
    (polynomialPairDirectional P Q x v).re = directional v P.val x := rfl

@[simp] theorem polynomialPairDirectional_im (P Q : totalDegreeSpace d k) (x v : E d) :
    (polynomialPairDirectional P Q x v).im = directional v Q.val x := rfl

theorem polynomialPairDirectional_continuous (P Q : totalDegreeSpace d k) :
    Continuous (Function.uncurry (polynomialPairDirectional P Q)) := by
  have hP1 : ContDiff ℝ 1 P.val := (totalDegree_contDiff P.property).of_le (by simp)
  have hQ1 : ContDiff ℝ 1 Q.val := (totalDegree_contDiff Q.property).of_le (by simp)
  have hP : Continuous (fderiv ℝ P.val) := hP1.continuous_fderiv (by norm_num)
  have hQ : Continuous (fderiv ℝ Q.val) := hQ1.continuous_fderiv (by norm_num)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((hP.comp continuous_fst).clm_apply continuous_snd).prodMk
      ((hQ.comp continuous_fst).clm_apply continuous_snd))

/-- Unit directions suffice, by the actual linearity of the Frechet
 derivative. This is a pointwise statement, not an intersection of AE
 statements indexed by an uncountable direction set. -/
theorem polynomialPair_fderiv_zero_of_unit_directions
    (P Q : totalDegreeSpace d k) (x : E d)
    (hz : ∀ v : E d, ‖v‖ ≤ 1 → polynomialPairDirectional P Q x v = 0) :
    fderiv ℝ P.val x = 0 ∧ fderiv ℝ Q.val x = 0 := by
  have hdir (v : E d) : directional v P.val x = 0 ∧ directional v Q.val x = 0 := by
    by_cases hv : v = 0
    · subst v
      simp [directional]
    · have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hunit : ‖(‖v‖⁻¹ : ℝ) • v‖ ≤ 1 := by
        calc
          ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), inv_mul_cancel₀ hnorm]
          _ ≤ 1 := le_rfl
      have h := hz ((‖v‖⁻¹ : ℝ) • v) hunit
      have hP := congrArg Complex.re h
      have hQ := congrArg Complex.im h
      simp only [polynomialPairDirectional_re, polynomialPairDirectional_im,
        Complex.zero_re, Complex.zero_im, directional, map_smul, smul_eq_mul] at hP hQ
      exact ⟨(mul_eq_zero.mp hP).resolve_left (inv_ne_zero hnorm),
        (mul_eq_zero.mp hQ).resolve_left (inv_ne_zero hnorm)⟩
  constructor
  · ext v
    exact (hdir v).1
  · ext v
    exact (hdir v).2

/-- Polynomial identity promotes vanishing on the actual open parent to
constant polynomials everywhere. No convexity or filled-closure identity
for that parent is needed at this stage. -/
theorem polynomialPair_constant_of_directional_zero
    (P Q : totalDegreeSpace d k) (U : TopologicalSpace.Opens (E d))
    (hne : (U : Set (E d)).Nonempty)
    (hz : ∀ x ∈ (U : Set (E d)), ∀ v : E d, ‖v‖ ≤ 1 →
      polynomialPairDirectional P Q x v = 0) :
    (∀ x, P.val x = P.val 0) ∧ (∀ x, Q.val x = Q.val 0) := by
  have hd (x : E d) (hx : x ∈ (U : Set (E d))) :=
    polynomialPair_fderiv_zero_of_unit_directions P Q x (hz x hx)
  exact ⟨totalDegree_constant_of_fderiv_zero_on_open P.property U.isOpen hne
      (fun x hx => (hd x hx).1),
    totalDegree_constant_of_fderiv_zero_on_open Q.property U.isOpen hne
      (fun x hx => (hd x hx).2)⟩

end RitzPk.Completion
