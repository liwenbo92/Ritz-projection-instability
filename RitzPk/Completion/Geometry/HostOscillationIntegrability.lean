import RitzPk.Completion.Geometry.HostOscillationSelection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped BigOperators ENNReal Topology

variable {d : ℕ}

def inverseDerivativeDifferenceSquare (T : MappedCell d) (x t : E d) : ℝ :=
  ∑ i : Fin d,
    ‖(fderiv ℝ T.inverse (x+t)-fderiv ℝ T.inverse x) (standardCoordinateVector i)‖^2

theorem inverseDerivativeDifferenceSquare_nonneg (T : MappedCell d) (x t : E d) :
    0≤ inverseDerivativeDifferenceSquare T x t :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem inverseDerivativeDifferenceSquare_measurable (T : MappedCell d) :
    Measurable (fun p : E d × E d => inverseDerivativeDifferenceSquare T p.1 p.2) := by
  apply Finset.measurable_sum
  intro i hi
  have he : Continuous (fun A : E d →L[ℝ] E d => A (standardCoordinateVector i)) :=
    continuous_id.clm_apply continuous_const
  exact (he.norm.pow 2).measurable.comp
    (((measurable_fderiv ℝ T.inverse).comp (measurable_fst.add measurable_snd)).sub
      ((measurable_fderiv ℝ T.inverse).comp measurable_fst))

theorem inverse_fderiv_norm_le (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) {x : E d} (hx : x∈interior T.cell) :
    ‖fderiv ℝ T.inverse x‖≤L :=
  norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hx)
    (closedCell_inverse_lipschitz T hL)

theorem inverseDerivativeDifferenceSquare_bound (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) {x t : E d}
    (hx : x∈interior T.cell) (hxt : x+t∈interior T.cell) :
    inverseDerivativeDifferenceSquare T x t≤4*(d : ℝ)*L^2 := by
  have hnorm : ‖fderiv ℝ T.inverse (x+t)-fderiv ℝ T.inverse x‖≤2*L :=
    (norm_sub_le _ _).trans (by linarith [inverse_fderiv_norm_le T hL hx, inverse_fderiv_norm_le T hL hxt])
  have hcol (i : Fin d) :
      ‖(fderiv ℝ T.inverse (x+t)-fderiv ℝ T.inverse x) (standardCoordinateVector i)‖≤2*L := by
    have h := (fderiv ℝ T.inverse (x+t)-fderiv ℝ T.inverse x).le_opNorm
      (standardCoordinateVector i)
    rw [standardCoordinateVector_eq_basis,(EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one,
      mul_one] at h
    rw [standardCoordinateVector_eq_basis]
    exact h.trans hnorm
  calc
    inverseDerivativeDifferenceSquare T x t≤∑ _i : Fin d,(2*L)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (by norm_num : (0:ℝ)≤2) hL.1.le)).mpr (hcol i)
    _=4*(d : ℝ)*L^2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem oscillation_product_inside (T : MappedCell d) (center : E d)
    {R r : ℝ} (hR : 0<R) (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell)
    {x t : E d} (hx : x∈ball center (2*R)) (ht : t∈ball (0:E d) r) :
    x∈interior T.cell ∧ x+t∈interior T.cell := by
  refine ⟨hinside ((ball_subset_ball (by linarith)) hx),?_⟩
  apply hinside
  have hn : ‖t‖<r := by simpa only [mem_ball,dist_zero_right] using ht
  have htri := dist_triangle (x+t) x center
  have he : dist (x+t) x=‖t‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  rw [he] at htri
  change dist x center<2*R at hx
  change dist (x+t) center<2*R+r
  linarith

/-- The full actual product integrand is integrable. This is an
independent low-branch gate, stronger than the high-only contradiction. -/
theorem inverseDerivativeDifferenceSquare_integrable_prod (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (center : E d)
    {R r : ℝ} (hR : 0<R) (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell) :
    Integrable (fun p : E d × E d => inverseDerivativeDifferenceSquare T p.1 p.2)
      ((volume.restrict (ball center (2*R))).prod (volume.restrict (ball (0:E d) r))) := by
  have hfin : (volume.prod volume) (ball center (2*R) ×ˢ ball (0:E d) r)≠⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top isBounded_ball.measure_lt_top.ne isBounded_ball.measure_lt_top.ne
  have hc : IntegrableOn (fun _ : E d × E d => 4*(d : ℝ)*L^2)
      (ball center (2*R) ×ˢ ball (0:E d) r) (volume.prod volume) := integrableOn_const hfin
  have hi : IntegrableOn (fun p : E d × E d => inverseDerivativeDifferenceSquare T p.1 p.2)
      (ball center (2*R) ×ˢ ball (0:E d) r) (volume.prod volume) := by
    apply hc.mono' (inverseDerivativeDifferenceSquare_measurable T).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet)]
      with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (inverseDerivativeDifferenceSquare_nonneg T p.1 p.2)]
    obtain ⟨hx,hxt⟩ := oscillation_product_inside T center hR hr hinside hp.1 hp.2
    exact inverseDerivativeDifferenceSquare_bound T hL hx hxt
  rwa [IntegrableOn,← Measure.prod_restrict] at hi

def inverseCenterOscillation (T : MappedCell d) (r : ℝ) (x : E d) : ℝ :=
  (volume (ball (0:E d) r)).toReal⁻¹ *
    ∫ t in ball (0:E d) r, inverseDerivativeDifferenceSquare T x t

theorem inverseCenterOscillation_nonneg (T : MappedCell d) (r : ℝ) (x : E d) :
    0≤ inverseCenterOscillation T r x :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg (fun t => inverseDerivativeDifferenceSquare_nonneg T x t))

theorem inverseCenterOscillation_integrable (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (center : E d)
    {R r : ℝ} (hR : 0<R) (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell) :
    IntegrableOn (inverseCenterOscillation T r) (ball center (2*R)) volume :=
  (inverseDerivativeDifferenceSquare_integrable_prod T hL center hR hr hinside).integral_prod_left.const_mul _

/-- Genuine Fubini, with the exact original raw oscillation and the
normalizing physical translation-ball volume retained. -/
theorem inverseCenterOscillation_integral_eq_raw (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (center : E d)
    {R r : ℝ} (hR : 0<R) (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell) :
    (∫ x in ball center (2*R),inverseCenterOscillation T r x)=
      rawInverseOscillation T center R r := by
  have hswap := integral_integral_swap (f := inverseDerivativeDifferenceSquare T)
    (inverseDerivativeDifferenceSquare_integrable_prod T hL center hR hr hinside)
  calc
    _=(volume (ball (0:E d) r)).toReal⁻¹ *
        ∫ x in ball center (2*R),∫ t in ball (0:E d) r,
          inverseDerivativeDifferenceSquare T x t := integral_const_mul _ _
    _=(volume (ball (0:E d) r)).toReal⁻¹ *
        ∫ t in ball (0:E d) r,∫ x in ball center (2*R),
          inverseDerivativeDifferenceSquare T x t :=
      congrArg (fun a : ℝ => (volume (ball (0:E d) r)).toReal⁻¹*a) hswap
    _=rawInverseOscillation T center R r := rfl

theorem inverseCenterOscillation_inner_integral_le (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (center : E d)
    {R r : ℝ} (hR : 0<R) (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell) :
    (∫ x in ball center R,inverseCenterOscillation T r x)≤
      rawInverseOscillation T center R r := by
  rw [← inverseCenterOscillation_integral_eq_raw T hL center hR hr hinside]
  apply integral_mono_measure
    (Measure.restrict_mono_set volume (ball_subset_ball (by linarith : R≤2*R)))
    (Eventually.of_forall (fun x => inverseCenterOscillation_nonneg T r x))
    (inverseCenterOscillation_integrable T hL center hR hr hinside)

/-- Translation identifies the same scalar average with the actual
physical ball about the later selected center; no averaged matrix occurs. -/
theorem inverseCenterOscillation_physical_ball (T : MappedCell d) (r : ℝ) (x : E d) :
    inverseCenterOscillation T r x=
      (volume (ball (0:E d) r)).toReal⁻¹ *
        ∫ y in ball x r, ∑ i : Fin d,
          ‖(fderiv ℝ T.inverse y-fderiv ℝ T.inverse x) (standardCoordinateVector i)‖^2 := by
  let f : E d → ℝ := fun y => ∑ i : Fin d,
    ‖(fderiv ℝ T.inverse y-fderiv ℝ T.inverse x) (standardCoordinateVector i)‖^2
  have he : (fun t => (ball x r).indicator f (x+t))=
      (ball (0:E d) r).indicator (fun t => f (x+t)) := by
    funext t
    have hmem : x+t∈ball x r ↔ t∈ball (0:E d) r := by
      simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero]
    by_cases ht : t∈ball (0:E d) r
    · simp only [Set.indicator_of_mem ht,Set.indicator_of_mem (hmem.mpr ht)]
    · simp only [Set.indicator_of_notMem ht,Set.indicator_of_notMem (mt hmem.mp ht)]
  have hi : (∫ y in ball x r,f y)=∫ t in ball (0:E d) r,f (x+t) := by
    calc
      _=∫ y,(ball x r).indicator f y := (integral_indicator isOpen_ball.measurableSet).symm
      _=∫ t,(ball x r).indicator f (x+t) :=
        (integral_add_left_eq_self ((ball x r).indicator f) x).symm
      _=∫ t in ball (0:E d) r,f (x+t) := by rw [he,integral_indicator isOpen_ball.measurableSet]
  rw [hi]
  rfl

end RitzPk.Completion.Geometry.Host
