import RitzPk.RawSupplySecant
import RitzMain.Geometry.ReferenceSimplexInradius

/-!
# Physical shape plus asymptotic affinity

The structural Hessian threshold and normalized metric constant are
chosen before any mesh. Both derivatives and full secants are controlled
on the closed reference simplex. The argument extends to convex
reference sets with two common radii.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open Completion.Geometry Set Metric

variable {d : ℕ} {T : MappedCell d} {r R a κ : ℝ}

/-- Both bounds have the actual physical diameter as length scale. -/
structure CellBounds (T : MappedCell d) (L : ℝ) : Prop where
  secants : ∀ x ∈ T.refCell, ∀ y ∈ T.refCell,
    (diam T.cell / L) * dist x y ≤ dist (T.forward x) (T.forward y) ∧
    dist (T.forward x) (T.forward y) ≤ L * diam T.cell * dist x y
  derivative : ∀ x ∈ T.refCell, ∀ v : E d,
    (diam T.cell / L) * ‖v‖ ≤ ‖fderiv ℝ T.forward x v‖ ∧
    ‖fderiv ℝ T.forward x v‖ ≤ L * diam T.cell * ‖v‖

theorem bounds_of_secantError (hr : 0 < r) (hR : 0 < R) (ha : 0 < a)
    (hdiam : diam T.refCell ≤ R)
    {w c : E d} (hw : closedBall w r ⊆ T.refCell)
    (hc : closedBall c (4*a*R) ⊆ T.cell)
    (he : ∀ z ∈ T.refCell, SecantError T (fderiv ℝ T.forward z) a)
    {L : ℝ} (hl : diam T.cell / L ≤ a)
    (hu : (diam T.cell + a*R) / r + a ≤ L * diam T.cell) :
    CellBounds T L := by
  have hA (z : E d) (hz : z ∈ T.refCell) (v : E d) :
      2*a * ‖v‖ ≤ ‖fderiv ℝ T.forward z v‖ ∧
      ‖fderiv ℝ T.forward z v‖ ≤ (diam T.cell + a*R) / r * ‖v‖ := by
    exact ⟨lower_of_dual ha ((he z hz).dual ha hR hdiam hc) v,
      ((fderiv ℝ T.forward z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((he z hz).upper ha.le hdiam hr hw) (norm_nonneg _))⟩
  constructor
  · intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    let X := T.forward x - T.forward y
    let Y := fderiv ℝ T.forward x (x-y)
    have hXY : ‖X-Y‖ ≤ a*‖x-y‖ := he x hx x hx y hy
    have hY : 2*a * ‖x-y‖ ≤ ‖Y‖ ∧ ‖Y‖ ≤ (diam T.cell + a*R) / r * ‖x-y‖ := hA x hx _
    change diam T.cell / L * ‖x-y‖ ≤ ‖X‖ ∧ ‖X‖ ≤ L * diam T.cell * ‖x-y‖
    constructor
    · refine (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans ?_
      have hYX := norm_le_norm_sub_add Y X
      rw [norm_sub_rev] at hYX
      linarith only [hY.1,hYX,hXY]
    · refine (norm_le_norm_sub_add X Y).trans ((add_le_add hXY hY.2).trans ?_)
      rw [← add_mul, add_comm a]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  · intro z hz v
    exact ⟨(mul_le_mul_of_nonneg_right (hl.trans (by linarith : a ≤ 2*a))
      (norm_nonneg v)).trans (hA z hz v).1, (hA z hz v).2.trans
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right ha.le).trans hu) (norm_nonneg _))⟩

/-- Lemma D with variable convex reference sets. No polynomial hypothesis
or regularity of the inverse is needed. -/
theorem lemmaD_of_radii (hd : 0 < d) (hr : 0 < r) (hR : 0 < R) (hκ : 0 < κ) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ T : MappedCell d,
      Convex ℝ T.refCell → diam T.refCell ≤ R →
      (∃ w, closedBall w r ⊆ T.refCell) →
      0 < diam T.cell → 0 < physicalInradius T.cell →
      diam T.cell / physicalInradius T.cell ≤ κ →
      (∀ x ∈ T.refCell, ContDiffAt ℝ 2 T.forward x) →
      (∀ x ∈ T.refCell, ‖iteratedFDeriv ℝ 2 T.forward x‖ ≤ η * diam T.cell) →
      CellBounds T L := by
  let u := 1 / (8 * κ * R)
  have hu : 0 < u := by unfold u; positivity
  let L := max u⁻¹ ((1 + u*R) / r + u)
  have hL : 0 < L := (inv_pos.mpr hu).trans_le (le_max_left _ _)
  refine ⟨u/R, L, div_pos hu hR, hL, ?_⟩
  rintro T hcv hdR ⟨w,hw⟩ hh hi hs hF h2
  obtain ⟨c,hc⟩ := NormalizedReference.physical_ball_of_shape hd T hκ hh hi hs
  let h := diam T.cell
  have hball : 4*(u*h)*R = h/(2*κ) := by
    unfold u
    field_simp
    ring
  rw [← hball] at hc
  refine bounds_of_secantError hr hR (mul_pos hu hh) hdR hw hc ?_ ?_ ?_
  · exact secantError_of_hessian hcv hdR hF (mul_nonneg (div_pos hu hR).le hh.le) h2
      (by change u/R*h*R ≤ u*h; rw [mul_right_comm, div_mul_cancel₀ _ hR.ne'])
  · have hiL : L⁻¹ ≤ u := by
      simpa only [one_div, inv_inv] using (one_div_le_one_div_of_le (inv_pos.mpr hu)
        (show u⁻¹ ≤ L from le_max_left _ _))
    change h / L ≤ u*h
    rw [div_eq_mul_inv, mul_comm h]
    exact mul_le_mul_of_nonneg_right hiL hh.le
  · calc
      _ = ((1 + u*R) / r + u) * h := by unfold h; ring
      _ ≤ L * h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le

/-- The fixed reference simplex form of Lemma D. -/
theorem lemmaD (hd : 0 < d) (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hκ : 0 < κ) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ T : MappedCell d,
      T.refCell = affineBasisHull b →
      0 < diam T.cell → 0 < physicalInradius T.cell →
      diam T.cell / physicalInradius T.cell ≤ κ →
      (∀ x ∈ T.refCell, ContDiffAt ℝ 2 T.forward x) →
      (∀ x ∈ T.refCell, ‖iteratedFDeriv ℝ 2 T.forward x‖ ≤ η * diam T.cell) →
      CellBounds T L := by
  obtain ⟨r,hr,hb⟩ := exists_centroid_inscribed_closedBall b
  obtain ⟨η,L,hη,hL,h⟩ := lemmaD_of_radii hd hr
    (add_pos_of_nonneg_of_pos (diam_nonneg (s := affineBasisHull b)) zero_lt_one) hκ
  refine ⟨η,L,hη,hL,?_⟩
  intro T hT
  apply h T
  · rw [hT]
    exact convex_convexHull ℝ _
  · rw [hT]
    exact le_add_of_nonneg_right zero_le_one
  · rw [hT]
    exact ⟨_,hb⟩

end RitzPk.RawSupply
