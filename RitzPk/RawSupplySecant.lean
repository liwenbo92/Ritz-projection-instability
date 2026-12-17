import RitzPk.Completion.Geometry.NormalizedReferenceMeasure
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A physical inball tests the dual of a linearization

All secants are tested on the closed reference cell. The physical cell
need not be convex. We use only a contained ball in the actual image and
the two-sided inverse identities, without differentiating the inverse.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev Set Metric

variable {d : ℕ} {T : MappedCell d} {r R a : ℝ} {A : E d →L[ℝ] E d}

/-- The linearization error is Lipschitz on the reference set. -/
def SecantError (T : MappedCell d) (A : E d →L[ℝ] E d) (a : ℝ) : Prop :=
  ∀ x ∈ T.refCell, ∀ y ∈ T.refCell,
    ‖(T.forward x - T.forward y) - A (x-y)‖ ≤ a * ‖x-y‖

theorem secantError_of_hessian (hc : Convex ℝ T.refCell) (hR : diam T.refCell ≤ R)
    (hF : ∀ x ∈ T.refCell, ContDiffAt ℝ 2 T.forward x)
    {b : ℝ} (hb : 0 ≤ b)
    (hh : ∀ x ∈ T.refCell, ‖iteratedFDeriv ℝ 2 T.forward x‖ ≤ b)
    (ha : b * R ≤ a) (z : E d) (hz : z ∈ T.refCell) :
    SecantError T (fderiv ℝ T.forward z) a := by
  let F := T.forward
  let D := fderiv ℝ F
  have hd (x : E d) (hx : x ∈ T.refCell) : DifferentiableAt ℝ D x :=
    ((hF x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hbound (x : E d) (hx : x ∈ T.refCell) : ‖fderiv ℝ D x‖ ≤ b := by
    have h : ‖iteratedFDeriv ℝ (1+1) F x‖ ≤ b := hh x hx
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one] at h
    exact h
  have hosc (x : E d) (hx : x ∈ T.refCell) : ‖D x - D z‖ ≤ a := by
    have ht := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (hd y hy).hasFDerivAt.hasFDerivWithinAt) hbound hz hx
    rw [← dist_eq_norm x z] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_left
      ((dist_le_diam_of_mem T.boundedRef hx hz).trans hR) hb).trans ha)
  have herr (x : E d) (hx : x ∈ T.refCell) :
      HasFDerivWithinAt (fun y => F y - D z y) (D x - D z) T.refCell x :=
    (((hF x hx).differentiableAt (by norm_num)).hasFDerivAt.sub
      (D z).hasFDerivAt).hasFDerivWithinAt
  intro x hx y hy
  have ht := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le herr hosc hy hx
  have he : (F x - F y) - D z (x-y) = (F x - D z x) - (F y - D z y) := by
    rw [map_sub]
    abel
  change ‖(F x - F y) - D z (x-y)‖ ≤ _
  rw [he]
  exact ht

private theorem ball_unit (c : E d) (hr : 0 ≤ r) {v : E d} (hv : ‖v‖ = 1) :
    r • v + c ∈ closedBall c r := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hr, hv, mul_one]

theorem SecantError.upper (he : SecantError T A a) (ha : 0 ≤ a)
    (hR : diam T.refCell ≤ R) (hr : 0 < r)
    {c : E d} (hc : closedBall c r ⊆ T.refCell) :
    ‖A‖ ≤ (diam T.cell + a * R) / r := by
  have hR0 := diam_nonneg.trans hR
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
    (div_nonneg (add_nonneg diam_nonneg (mul_nonneg ha hR0)) hr.le)
  intro v hv
  let x := r • v + c
  have hx : x ∈ T.refCell := hc (ball_unit c hr.le hv)
  have hc' := hc (mem_closedBall_self hr.le)
  have h := norm_le_norm_sub_add (A (x-c)) (T.forward x - T.forward c)
  rw [norm_sub_rev (A (x-c))] at h
  have hf : ‖T.forward x - T.forward c‖ ≤ diam T.cell := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem T.compactCell.isBounded (T.mapsForward hx) (T.mapsForward hc')
  have hd : ‖x-c‖ ≤ R := by
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem T.boundedRef hx hc').trans hR
  have hb := h.trans (add_le_add
    ((he x hx c hc').trans (mul_le_mul_of_nonneg_left hd ha)) hf)
  rw [show x-c = r • v from add_sub_cancel_right _ _, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr, add_comm, mul_comm r] at hb
  exact (le_div_iff₀ hr).mpr hb

/-- Width in every dual direction. The physical radius is four times
the absolute error budget on a reference pair. -/
theorem SecantError.dual (he : SecantError T A a) (ha : 0 < a)
    (hR : 0 < R) (hdiam : diam T.refCell ≤ R)
    {c : E d} (hc : closedBall c (4*a*R) ⊆ T.cell) (φ : E d →L[ℝ] ℝ) :
    2*a * ‖φ‖ ≤ ‖φ.comp A‖ := by
  let s := 4*a*R
  have hs : 0 < s := by unfold s; positivity
  have hb : ‖s • φ‖ ≤ ‖φ‖ * (a*R) + ‖φ.comp A‖ * R := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    let x := T.inverse (s • v + c)
    let y := T.inverse c
    have hx' : s • v + c ∈ T.cell := hc (ball_unit c hs.le hv)
    have hy' := hc (mem_closedBall_self hs.le)
    have hx : x ∈ T.refCell := T.mapsInverse hx'
    have hy : y ∈ T.refCell := T.mapsInverse hy'
    have hd : ‖x-y‖ ≤ R := by
      rw [← dist_eq_norm]
      exact (dist_le_diam_of_mem T.boundedRef hx hy).trans hdiam
    have hi : (s • φ) v = φ (T.forward x - T.forward y) := by
      rw [show T.forward x = s • v + c from T.rightInverse hx',
        show T.forward y = c from T.rightInverse hy', add_sub_cancel_right, map_smul]
      rfl
    rw [hi]
    refine (norm_le_norm_sub_add _ (φ (A (x-y)))).trans (add_le_add ?_ ?_)
    · rw [← map_sub]
      exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((he x hx y hy).trans (mul_le_mul_of_nonneg_left hd ha.le)) (norm_nonneg _))
    · exact ((φ.comp A).le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hb
  unfold s at hb
  apply (mul_le_mul_iff_left₀ hR).mp
  linarith only [hb, mul_nonneg (mul_nonneg ha.le hR.le) (norm_nonneg φ)]

theorem lower_of_dual (ha : 0 < a)
    (hb : ∀ φ : E d →L[ℝ] ℝ, 2*a * ‖φ‖ ≤ ‖φ.comp A‖) (v : E d) :
    2*a * ‖v‖ ≤ ‖A v‖ := by
  let B := ((ContinuousLinearMap.compL ℝ (E d) (E d) ℝ).flip A).toLinearMap
  have hsurj : Function.Surjective B := by
    apply LinearMap.injective_iff_surjective.mp
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro φ hφ
    have h : 2*a * ‖φ‖ ≤ ‖B φ‖ := hb φ
    rw [hφ, norm_zero] at h
    apply norm_eq_zero.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right h (by positivity)) (norm_nonneg _)
  by_cases h0 : ‖v‖ = 0
  · rw [h0, mul_zero]
    exact norm_nonneg _
  obtain ⟨g,hg,hv⟩ := exists_dual_vector ℝ v h0
  obtain ⟨φ,hφ⟩ := hsurj g
  change φ.comp A = g at hφ
  have hφ' := hb φ
  rw [hφ, hg] at hφ'
  have he : ‖φ (A v)‖ = ‖v‖ := by
    change ‖(φ.comp A) v‖ = _
    rw [hφ, hv]
    simp
  calc
    _ = 2*a * ‖φ (A v)‖ := by rw [he]
    _ ≤ 2*a * (‖φ‖ * ‖A v‖) :=
      mul_le_mul_of_nonneg_left (φ.le_opNorm _) (by positivity)
    _ ≤ ‖A v‖ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) hφ'

end RitzPk.RawSupply
