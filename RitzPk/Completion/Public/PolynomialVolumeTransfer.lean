import RitzPk.Completion.Public.PolynomialSingleSupply
import RitzPk.Completion.Core.PolynomialThresholdLevels
import RitzPk.Completion.Geometry.PieceNormalTangentialModulus

/-! A common estimate on the reconstructed charts is used in three
different ways. Keep the dilation, the argument of each derivative and
the actual chart fixed when changing the Holder exponent. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Filter Set
open scoped Classical Topology BigOperators

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : BoundaryPresentation Ω q} {R : FixedRealization Ω}

/-- A quantitative target for the boundary extension construction.
The derivative on the left is that of the actual volume map. -/
structure JetTransfer (P : BoundaryPresentation Ω q) (R : FixedRealization Ω) where
  coefficient : ℝ
  nonneg : 0 ≤ coefficient
  stretch : ℝ
  stretch_ge : 1 ≤ stretch
  estimate : ∀ i, ∀ x ∈ (R.mesh.T i).refCell, ∀ y ∈ (R.mesh.T i).refCell,
    ‖iteratedFDeriv ℝ q (R.mesh.T i).forward x -
      iteratedFDeriv ℝ q (R.mesh.T i).forward y‖ ≤
        coefficient * commonBoundaryModulus P (stretch * dist x y)

theorem boundary_power (P : BoundaryPresentation Ω q) {α : ℝ}
    (ha : 0 < α) (hP : P.Holder α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      commonBoundaryModulus P t ≤ t + C * t^α := by
  unfold BoundaryPresentation.Holder TopDerivativeHolder at hP
  choose c hc ho using hP
  have hb : 0 ≤ ∑ i, c i := Finset.sum_nonneg (fun i _ => hc i)
  refine ⟨_, hb, ?_⟩
  intro t ht
  unfold commonBoundaryModulus
  rw [abs_of_nonneg ht]
  apply add_le_add le_rfl
  apply Real.sSup_le
  · rintro v ⟨i, x, hx, y, hy, hxy, rfl⟩
    exact (ho i x hx y hy).trans (mul_le_mul
      (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i))
      (Real.rpow_le_rpow dist_nonneg hxy ha.le) (Real.rpow_nonneg dist_nonneg _) hb)
  · exact mul_nonneg hb (Real.rpow_nonneg ht _)

namespace JetTransfer
variable (J : JetTransfer P R)

theorem stretch_pos : 0 < J.stretch := zero_lt_one.trans_le J.stretch_ge

theorem volume {t : ℝ} (ht : 0 ≤ t) :
    fullVolumeModulus R q t ≤
      (1 + J.coefficient) * commonBoundaryModulus P (J.stretch * t) := by
  have hd : 0 ≤ J.stretch * t := mul_nonneg J.stretch_pos.le ht
  unfold fullVolumeModulus
  rw [abs_of_nonneg ht, add_mul, one_mul]
  apply add_le_add
  · exact (le_mul_of_one_le_left ht J.stretch_ge).trans
      (Geometry.PieceNormal.commonBoundaryModulus_ge_radius P hd)
  apply Real.sSup_le
  · rintro v ⟨i, x, hx, y, hy, hxy, rfl⟩
    exact (J.estimate i x hx y hy).trans (mul_le_mul_of_nonneg_left
      ((commonBoundaryModulus_monotoneOn P) (mul_nonneg J.stretch_pos.le dist_nonneg)
        hd (mul_le_mul_of_nonneg_left hxy J.stretch_pos.le)) J.nonneg)
  · exact mul_nonneg J.nonneg (commonBoundaryModulus_nonneg P _)

include J in
/-- An exponent is used only after choosing the reconstruction. The
constant may depend on the exponent and on the original closed cell. -/
theorem holder {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (hP : P.Holder α)
    (i : Fin R.mesh.n) :
    TopDerivativeHolder q α (R.mesh.T i).forward (R.mesh.T i).refCell := by
  obtain ⟨C, hC, hp⟩ := boundary_power P ha hP
  let S := (R.mesh.T i).refCell
  have hb : Bornology.IsBounded S := by
    unfold S
    rw [R.mesh.refSimplex]
    exact ((Set.finite_range _).isCompact_convexHull ℝ).isBounded
  let b := max 1 (Metric.diam S)
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  have hl := J.stretch_pos
  have hc := J.nonneg
  refine ⟨J.coefficient * (J.stretch * b + C * J.stretch^α), by positivity, ?_⟩
  intro x hx y hy
  have hxy : dist x y ≤ b * dist x y^α := by
    rcases le_total (dist x y) 1 with h | h
    · have hpow : dist x y ≤ dist x y^α := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h ha.le ha1
      exact hpow.trans (le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) hb1)
    · exact ((Metric.dist_le_diam_of_mem hb hx hy).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right hb0 (Real.one_le_rpow h ha.le))
  have he := hp (J.stretch * dist x y) (mul_nonneg hl.le dist_nonneg)
  rw [Real.mul_rpow hl.le dist_nonneg] at he
  refine (J.estimate i x hx y hy).trans ?_
  rw [mul_assoc J.coefficient]
  apply mul_le_mul_of_nonneg_left _ hc
  refine he.trans ?_
  rw [add_mul, mul_assoc J.stretch b, mul_assoc C]
  exact add_le_add (mul_le_mul_of_nonneg_left hxy hl.le) le_rfl

include J in
/-- P09 uses one good-scale predicate for all the original pieces. Its
constant and both dilations are paid before the separated subsequence. -/
theorem favorable_volume_levels (hq : 1 ≤ q)
    (hgood : FavorableLowerDensity (commonBoundaryModulus P))
    {D A ρ ν : ℝ} (hD : 0 < D) (hA : 0 < A) (hρ : 0 < ρ) (hν : 1 < ν)
    (start gap : ℕ) :
    ∃ W : Levels q (polynomialInterpolationError q
      (fun t => fullVolumeModulus R q (D*t))) start gap, W.Paid A ν ρ := by
  obtain ⟨m, r, T, B, h⟩ := favorable_history P hq hgood
    (add_pos_of_pos_of_nonneg zero_lt_one J.nonneg) (mul_pos J.stretch_pos hD)
    hA hν hρ start gap
  let W : Levels q (polynomialInterpolationError q
      (fun t => fullVolumeModulus R q (D*t))) start gap := {
    m := m
    r := r
    ready := (h 0).1
    before := fun i => (h i).2.1
    step := fun i => (Nat.le_succ _).trans (h i).2.2.1
    dominates := fun i => (h i).2.2.2.1
    linear := by
      refine ⟨(T:ℝ)+B, by positivity, ?_⟩
      intro i
      have hu : (r i:ℝ) ≤ T+(B:ℝ)*((i:ℝ)+1) := by exact_mod_cast (h i).2.2.2.2.1
      linarith [mul_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T) (Nat.cast_nonneg i)]
    interpolation := by
      intro i
      have hu := (h i).2.2.2.2.2.1
      have hv := J.volume (mul_nonneg hD.le (dyadic_pos (r i)).le)
      rw [← mul_assoc J.stretch] at hv
      refine (mul_le_mul_of_nonneg_left hv (pow_nonneg (dyadic_pos (r i)).le (q-1))).trans ?_
      simpa only [polynomialInterpolationError, unit_scale_comp, Function.comp_apply] using hu }
  refine ⟨W, ?_⟩
  intro i
  change A*dyadic (m i)^ν ≤ retainedHistoryFloor (dyadic ∘ r) (dyadic ∘ m) ρ i
  simpa only [unit_scale_comp, Function.comp_apply] using (h i).2.2.2.2.2.2.2

end JetTransfer
end RitzPk.Completion.Public.PolynomialHistory
