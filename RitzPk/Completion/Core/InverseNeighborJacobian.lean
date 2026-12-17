import RitzPk.Completion.Core.InverseNeighborCofactor
import RitzPk.Completion.Core.CoordinateNecessityPullback
import RitzPk.Completion.Core.CoordinateNecessityReference
import RitzPk.Completion.Geometry.HostInteriorChangeVariables

/-!
# Whole-cell inverse Jacobian and the full polynomial L1 gradient

The true inverse change of variables is first extended from the actual
physical interior to the original closed cell.  Only null frontiers and
the individual chart's genuine Lipschitz null transport are used.

The L1 derivative transport, rather than L2 transport, is essential:
the actual Jacobian times the full reference derivative is bounded by
the (d-1)-homogeneous cofactor and the physical derivative.  The final
constant has no uniform forward derivative premise.  Individual chart
constants appear solely in differentiability and integrability proofs.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open Geometry.Host CoordinateNecessity
open scoped Classical ENNReal NNReal Topology

variable {d k : ℕ}

theorem cell_ae_eq_interior (T : MappedCell d)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell) :
    T.cell =ᵐ[volume] interior T.cell := by
  have h := (ae_restrict_iff' T.compactCell.measurableSet).mp hInt
  filter_upwards [h] with x hx
  exact propext ⟨hx,fun hy => interior_subset (s := T.cell) hy⟩

theorem inverse_interior_ae_eq_reference (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell) :
    (T.inverse '' interior T.cell) =ᵐ[volume] T.refCell := by
  have hp := closedCell_ae_forward T hT hInt
  have h := (ae_restrict_iff' (chart_ref_compact T).measurableSet).mp hp
  filter_upwards [h] with y hy
  apply propext
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact T.mapsInverse (interior_subset hx)
  · intro hyr
    exact ⟨T.forward y,hy hyr,T.leftInverse hyr⟩

/-- Literal whole-cell formula.  The pointwise determinant is DG at
the actual physical point, and the density uses the original inverse. -/
theorem inverse_integral_closedCell (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (g : E d → V) :
    (∫ y in T.refCell,g y) =
      ∫ x in T.cell, |(fderiv ℝ T.inverse x).det| • g (T.inverse x) := by
  calc
    _ = ∫ y in T.inverse '' interior T.cell,g y := by
      rw [Measure.restrict_congr_set (inverse_interior_ae_eq_reference T hT hInt)]
    _ = ∫ x in interior T.cell,|(fderiv ℝ T.inverse x).det| • g (T.inverse x) :=
      closedCell_inverse_integral_image T hT isOpen_interior.measurableSet Subset.rfl g
    _ = _ := by rw [Measure.restrict_congr_set (cell_ae_eq_interior T hInt)]

theorem inverse_lintegral_closedCell (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    (g : E d → ℝ≥0∞) :
    (∫⁻ y in T.refCell,g y) =
      ∫⁻ x in T.cell,ENNReal.ofReal |(fderiv ℝ T.inverse x).det| * g (T.inverse x) := by
  calc
    _ = ∫⁻ y in T.inverse '' interior T.cell,g y := by
      rw [Measure.restrict_congr_set (inverse_interior_ae_eq_reference T hT hInt)]
    _ = ∫⁻ x in interior T.cell,
        ENNReal.ofReal |(fderiv ℝ T.inverse x).det| * g (T.inverse x) :=
      closedCell_inverse_lintegral_image T hT isOpen_interior.measurableSet Subset.rfl g
    _ = _ := by rw [Measure.restrict_congr_set (cell_ae_eq_interior T hInt)]

/-- The complete scalar polynomial has its actual chain-rule
derivative almost everywhere on the original closed physical cell. -/
theorem polynomialPull_fderiv_ae (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    (p : totalDegreeSpace d k) :
    ∀ᵐ x ∂volume.restrict T.cell,
      fderiv ℝ (physicalPull T p.val) x =
        (fderiv ℝ p.val (T.inverse x)).comp (fderiv ℝ T.inverse x) := by
  filter_upwards [closedCell_ae_inverse_differentiable T hT,hInt] with x hx hi
  exact (((totalDegree_contDiff p.property).differentiable (by simp) (T.inverse x)).hasFDerivAt.comp x (hx hi).hasFDerivAt).fderiv

theorem polynomialPull_gradient_norm_integrable (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    (p : totalDegreeSpace d k) :
    IntegrableOn (fun x => ‖fderiv ℝ (physicalPull T p.val) x‖) T.cell volume := by
  letI : IsFiniteMeasure (volume.restrict T.cell) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using T.compactCell.measure_lt_top⟩
  obtain ⟨A,hA⟩ := polynomial_lipschitzOn_compact_convex T.refCell
    (chart_ref_compact T) hconv p
  have hD := physicalPull_derivative_comparison_ae T hconv hInt
    (closedCell_forward_lipschitz T hT) (closedCell_inverse_lipschitz T hT) hA
  have href := closedCell_ae_inverse T hT
    (local_lipschitz_derivative_norm_bound hconv hA)
  apply (integrable_const (L*(A:ℝ))).mono'
    ((measurable_fderiv ℝ (physicalPull T p.val)).norm.aestronglyMeasurable.restrict)
  filter_upwards [hD,href] with x hx hy
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact hx.1.trans (mul_le_mul_of_nonneg_left hy hT.1.le)

/-- Actual cofactor domination at every relevant a.e. point, with
the arbitrary full-polynomial covector and its physical derivative. -/
theorem polynomial_inverseJacobian_ae (T : MappedCell d) {L K C : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hcofactor : ∀ A : E d →L[ℝ] E d,
      ‖operatorCofactor A‖ ≤ C*‖A‖^(d-1))
    (hinverse : ∀ᵐ x ∂volume.restrict T.cell, ‖fderiv ℝ T.inverse x‖ ≤ K)
    (p : totalDegreeSpace d k) :
    ∀ᵐ x ∂volume.restrict T.cell,
      |(fderiv ℝ T.inverse x).det| *‖fderiv ℝ p.val (T.inverse x)‖ ≤
        C*K^(d-1)*‖fderiv ℝ (physicalPull T p.val) x‖ := by
  filter_upwards [polynomialPull_fderiv_ae T hT hInt p,hinverse] with x hx hB
  have h := covector_inverseJacobian_bound hC hcofactor
    (fderiv ℝ p.val (T.inverse x)) (fderiv ℝ T.inverse x)
  rw [← hx] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hB _) hC)
    (norm_nonneg _))

/-- The L1 transfer is the important inverse-only estimate.  It
cannot be replaced by reference L2 transport using a forward bound. -/
theorem polynomial_reference_gradient_L1_le (T : MappedCell d) {L K C : ℝ}
    (hT : ClosedCellBiLipschitz T L) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hcofactor : ∀ A : E d →L[ℝ] E d,
      ‖operatorCofactor A‖ ≤ C*‖A‖^(d-1))
    (hinverse : ∀ᵐ x ∂volume.restrict T.cell, ‖fderiv ℝ T.inverse x‖ ≤ K)
    (p : totalDegreeSpace d k) :
    (∫ y in T.refCell,‖fderiv ℝ p.val y‖) ≤
      C*K^(d-1)*(∫ x in T.cell,‖fderiv ℝ (physicalPull T p.val) x‖) := by
  have hbound := polynomial_inverseJacobian_ae T hT hInt hK hC hcofactor hinverse p
  have hnorm := polynomialPull_gradient_norm_integrable T hT hconv hInt p
  have hm : Measurable (fun x =>
      |(fderiv ℝ T.inverse x).det| *‖fderiv ℝ p.val (T.inverse x)‖) :=
    (continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ T.inverse))).mul (((measurable_fderiv ℝ p.val).norm).comp T.inverseMeasurable)
  have hweighted : IntegrableOn (fun x =>
      |(fderiv ℝ T.inverse x).det| *‖fderiv ℝ p.val (T.inverse x)‖) T.cell volume := by
    apply (hnorm.const_mul (C*K^(d-1))).mono' hm.aestronglyMeasurable.restrict
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact hx
  rw [inverse_integral_closedCell T hT hInt]
  simp only [smul_eq_mul]
  calc
    _ ≤ ∫ x in T.cell,C*K^(d-1)*‖fderiv ℝ (physicalPull T p.val) x‖ :=
      integral_mono_ae hweighted (hnorm.const_mul _) hbound
    _ = _ := integral_const_mul _ _

end RitzPk.Completion.InverseNeighbor
