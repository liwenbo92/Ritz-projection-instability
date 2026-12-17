import RitzPk.Completion.Geometry.HostLowMetric
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped BigOperators ENNReal Topology Pointwise

variable {d : ℕ}

theorem ball_volume_center (center : E d) (R : ℝ) :
    volume (ball center R)=volume (ball (0:E d) R) := by
  have he : (fun x : E d => center+x) ⁻¹' ball center R=ball (0:E d) R := by
    ext x
    simp only [mem_preimage,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero]
  have h := measure_preimage_add volume center (ball center R)
  rw [he] at h
  exact h.symm

theorem ball_volume_scale {r : ℝ} (hr : 0<r) :
    (volume (ball (0:E d) r)).toReal=
      r^d*(volume (ball (0:E d) 1)).toReal := by
  have he : r • ball (0:E d) 1=ball (0:E d) r := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hn : ‖z‖<1 := by simpa only [mem_ball,dist_zero_right] using hz
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      nlinarith
    · intro hx
      have hn : ‖x‖<r := by simpa only [mem_ball,dist_zero_right] using hx
      refine ⟨r⁻¹ • x,?_,smul_inv_smul₀ hr.ne' x⟩
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      rw [← div_eq_inv_mul]
      exact (div_lt_one hr).mpr hn
  rw [← he,Measure.addHaar_smul_of_nonneg volume hr.le,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

theorem lowAffineInsertion_absDet_mul (A : E d ≃L[ℝ] E d)
    {σ : ℝ} (hσ : 0<σ) :
    |(σ • A.symm.toContinuousLinearMap).det| * |A.toContinuousLinearMap.det|=σ^d := by
  have he : (σ • A.symm.toContinuousLinearMap).comp A.toContinuousLinearMap=
      σ • ContinuousLinearMap.id ℝ (E d) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,A.symm_apply_apply]
  have hd : (σ • A.symm.toContinuousLinearMap).det*A.toContinuousLinearMap.det=σ^d := by
    change ((σ • A.symm.toContinuousLinearMap).toLinearMap).det*
      A.toContinuousLinearMap.toLinearMap.det=_
    rw [← LinearMap.det_comp]
    change ((σ • A.symm.toContinuousLinearMap).comp A.toContinuousLinearMap).det=_
    rw [he]
    change (σ • (LinearMap.id : E d →ₗ[ℝ] E d)).det=_
    rw [LinearMap.det_smul,LinearMap.det_id,finrank_euclideanSpace_fin,mul_one]
  simpa only [abs_mul,abs_of_pos (pow_pos hσ d)] using congrArg abs hd

/-- Exact affine change of variables for the actual same-center map. -/
theorem lowAffineInsertion_integral_image (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) {Q : Set (E d)} (hQ : MeasurableSet Q) (g : E d → ℝ) :
    (∫ y in lowAffineInsertion p A σ hσ '' Q,g y)=
      |(σ • A.symm.toContinuousLinearMap).det| *
        ∫ ξ in Q,g (lowAffineInsertion p A σ hσ ξ) := by
  calc
    _=∫ ξ in Q,|(σ • A.symm.toContinuousLinearMap).det| •
        g (lowAffineInsertion p A σ hσ ξ) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hQ
        (fun ξ hξ => (lowAffineInsertion_hasFDerivAt p A σ hσ ξ).hasFDerivWithinAt)
        (lowAffineInsertion p A σ hσ).injective.injOn g
    _=_ := by simp only [smul_eq_mul]; exact integral_const_mul _ _

theorem inverseDeviationSquare_reference_eq (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (A : E d ≃L[ℝ] E d) {S : Set (E d)}
    (hS : IsCompact S) (hsub : S⊆interior T.refCell) :
    (∫ y in S,inverseDeviationSquare T A (T.forward y))=
      ∫ x in T.forward '' S,|(fderiv ℝ T.inverse x).det| * inverseDeviationSquare T A x := by
  have hV : IsCompact (T.forward '' S) :=
    hS.image_of_continuousOn (T.forwardCont.mono (hsub.trans interior_subset))
  have hVsub : T.forward '' S⊆interior T.cell := by
    rintro _ ⟨y,hy,rfl⟩
    exact hF (hsub hy)
  have he : T.inverse '' (T.forward '' S)=S := by
    ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      simpa only [T.leftInverse (interior_subset (hsub hz))] using hz
    · intro hy
      exact ⟨T.forward y,⟨y,hy,rfl⟩,T.leftInverse (interior_subset (hsub hy))⟩
  calc
    _=∫ y in T.inverse '' (T.forward '' S),
        inverseDeviationSquare T A (T.forward y) := by rw [he]
    _=∫ x in T.forward '' S,|(fderiv ℝ T.inverse x).det| •
        inverseDeviationSquare T A (T.forward (T.inverse x)) :=
      closedCell_inverse_integral_image T hT hV.measurableSet hVsub _
    _=_ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      rw [T.rightInverse (interior_subset (hVsub hx)),smul_eq_mul]

/-- Actual inverse Jacobian domination, before the affine rescaling. -/
theorem inverseDeviationSquare_reference_bound (T : MappedCell d) {L J : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (hJ : 0≤J) (hdet : ∀ M : E d →L[ℝ] E d,‖M‖≤L → |M.det|≤J)
    (A : E d ≃L[ℝ] E d) (hAi : ‖A.symm.toContinuousLinearMap‖≤L)
    {S : Set (E d)} (hS : IsCompact S) (hsub : S⊆interior T.refCell)
    (x₀ : E d) (r : ℝ) (himage : T.forward '' S⊆ball x₀ r)
    (hball : ball x₀ r⊆interior T.cell) :
    (∫ y in S,inverseDeviationSquare T A (T.forward y))≤
      J*(∫ x in ball x₀ r,inverseDeviationSquare T A x) := by
  have hV : IsCompact (T.forward '' S) :=
    hS.image_of_continuousOn (T.forwardCont.mono (hsub.trans interior_subset))
  have hVsub : T.forward '' S⊆interior T.cell := himage.trans hball
  have hiV := inverseDeviationSquare_integrable T hT A hAi hV.measurableSet
    hV.isBounded.measure_lt_top.ne hVsub
  have hiB := inverseDeviationSquare_integrable T hT A hAi isOpen_ball.measurableSet
    isBounded_ball.measure_lt_top.ne hball
  have hm : Measurable (fun x => |(fderiv ℝ T.inverse x).det| * inverseDeviationSquare T A x) :=
    (continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ T.inverse))).mul
      (inverseDeviationSquare_measurable T A)
  have hb : ∀ᵐ x ∂volume.restrict (T.forward '' S),
      |(fderiv ℝ T.inverse x).det| * inverseDeviationSquare T A x≤
        J*inverseDeviationSquare T A x := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right
      (hdet _ (inverse_fderiv_norm_le T hT (hVsub hx)))
      (inverseDeviationSquare_nonneg T A x)
  have hiWeighted : IntegrableOn
      (fun x => |(fderiv ℝ T.inverse x).det| * inverseDeviationSquare T A x)
      (T.forward '' S) volume := by
    apply (hiV.const_mul J).mono' hm.aestronglyMeasurable.restrict
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (abs_nonneg _) (inverseDeviationSquare_nonneg T A x))]
    exact hx
  rw [inverseDeviationSquare_reference_eq T hT hF A hS hsub]
  calc
    _≤∫ x in T.forward '' S,J*inverseDeviationSquare T A x :=
      integral_mono_ae hiWeighted (hiV.const_mul J) hb
    _=J*(∫ x in T.forward '' S,inverseDeviationSquare T A x) := integral_const_mul _ _
    _≤J*(∫ x in ball x₀ r,inverseDeviationSquare T A x) :=
      mul_le_mul_of_nonneg_left
        (integral_mono_measure (Measure.restrict_mono_set volume himage)
          (Eventually.of_forall (fun x => inverseDeviationSquare_nonneg T A x)) hiB) hJ

end RitzPk.Completion.Geometry.Host
