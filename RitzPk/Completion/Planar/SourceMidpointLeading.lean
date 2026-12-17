import RitzPk.Completion.Planar.SourceMidpointTransport

/-!
# Exact full leading minimum on the permitted source-midpoint geometry

The physical midpoint maps have a continuous piecewise affine shear.
Subtracting that whole shear times p' is a translation of the entire
refined field, including every independent source-cut mode. Its bottom
trace is zero and its top trace is the original full mismatch
`d+(t-a)*p'`. The inherited refined-strip minimum therefore gives the
same exact `collarMinimumEnergy` as on the original two-cell strip.

The statements below include actual arbitrary physical fields through
their constructed fixed-midpoint pullback. They concern the leading
cofactor integral on that fixed mesh; a uniform finite-width physical
comparison remains necessary before a global limiting assertion.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def sourceMidpointShearPolynomial (a w : ℝ) (e j : Fin 4) : totalDegreeSpace 2 1 :=
  ⟨fun x => a*x 1+sourceMidpointShear w e j x,by
    exact (totalDegreeSpace 2 1).add_mem
      ((totalDegreeSpace 2 1).smul_mem a (coordinate_mem 2 1))
      ((totalDegreeSpace 2 1).add_mem
        ((totalDegreeSpace 2 1).add_mem (const_mem 2 1 (sourceMidpointShearConstant w e j))
          ((totalDegreeSpace 2 1).smul_mem (sourceMidpointShearT w e j) (coordinate_mem 2 0)))
        ((totalDegreeSpace 2 1).smul_mem (sourceMidpointShearR w e j) (coordinate_mem 2 1)))⟩

def sourceMidpointCorrection (hk : 0 < k) (a w : ℝ) (e j : Fin 4)
    (q : totalDegreeSpace 1 k) : totalDegreeSpace 2 k :=
  ⟨fun x => (a*x 1+sourceMidpointShear w e j x)*
    directional (linePoint 1) q.val (horizontalLinear x),
    totalDegreeSpace_mono (show 1+(k-1)≤k by omega)
      (totalDegree_mul_mem (sourceMidpointShearPolynomial a w e j).property
        (totalDegree_comp_affine (directional_totalDegree_mem (linePoint 1) q.property)
          horizontalLinear.toAffineMap))⟩

@[simp] theorem sourceMidpointCorrection_value (hk : 0 < k) (a w : ℝ) (e j : Fin 4)
    (q : totalDegreeSpace 1 k) (t r : ℝ) :
    (sourceMidpointCorrection hk a w e j q).val (stripPoint t r)=
      (a*r+sourceMidpointShear w e j (stripPoint t r))*lineValue (lineDerivative q) t := rfl

theorem sourceMidpointCorrection_derivativeR (hk : 0 < k) (a w : ℝ) (e j : Fin 4)
    (q : totalDegreeSpace 1 k) (x : E 2) :
    stripDerivativeR (sourceMidpointCorrection hk a w e j q).val x=
      (a+sourceMidpointShearR w e j)*lineValue (lineDerivative q) (x 0) := by
  have hs : HasDerivAt
      (fun r : ℝ => a*r+sourceMidpointShear w e j (stripPoint (x 0) r))
      (a+sourceMidpointShearR w e j) (x 1) := by
    have he : (fun r : ℝ => a*r+sourceMidpointShear w e j (stripPoint (x 0) r))=
        fun r => (a+sourceMidpointShearR w e j)*r+
          (sourceMidpointShearConstant w e j+sourceMidpointShearT w e j*x 0) := by
      funext r
      simp [sourceMidpointShear,stripPoint]
      ring
    rw [he]
    simpa only [mul_one] using ((hasDerivAt_id' (x 1)).const_mul
      (a+sourceMidpointShearR w e j)).add_const
        (sourceMidpointShearConstant w e j+sourceMidpointShearT w e j*x 0)
  have hc : HasDerivAt
      (fun r => (sourceMidpointCorrection hk a w e j q).val (stripPoint (x 0) r))
      ((a+sourceMidpointShearR w e j)*lineValue (lineDerivative q) (x 0)) (x 1) := by
    simpa only [sourceMidpointCorrection_value] using hs.mul_const
      (lineValue (lineDerivative q) (x 0))
  have hd := stripDerivativeR_of_fibre (sourceMidpointCorrection hk a w e j q)
    (x 0) (x 1) _ hc
  simpa only [stripPoint_coordinates] using hd

def sourceMidpointCorrected (hk : 0 < k) (a w : ℝ) (e : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) : RitzPk.Strip.RefinedField k where
  cell j := V.cell j-sourceMidpointCorrection hk a w e j q
  bottom := by
    intro t ht
    change (V.cell 0).val (RitzPk.Strip.point t 0)-
      (sourceMidpointCorrection hk a w e 0 q).val (stripPoint t 0)=0
    rw [V.bottom t ht,sourceMidpointCorrection_value,sourceMidpointShear_bottom]
    ring
  joint := by
    intro j t ht
    change (V.cell j.castSucc).val (RitzPk.Strip.point t _)-
      (sourceMidpointCorrection hk a w e j.castSucc q).val (stripPoint t _)=
        (V.cell j.succ).val (RitzPk.Strip.point t _)-
          (sourceMidpointCorrection hk a w e j.succ q).val (stripPoint t _)
    rw [V.joint j t ht,sourceMidpointCorrection_value,sourceMidpointCorrection_value,
      sourceMidpointShear_joint]

theorem sourceMidpointCorrected_top (hk : 0 < k) (a w : ℝ) (e : Fin 4)
    (q d : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k)
    (htop : V.top=linePolynomialOf d) :
    (sourceMidpointCorrected hk a w e q V).top=
      linePolynomialOf (materialStripMismatch hk a q d) := by
  apply polynomial_eq_of_all_evaluations
  intro t
  rw [RitzPk.Strip.RefinedField.top_eval,linePolynomialOf_eval]
  change (V.cell 3).val (stripPoint t 1)-
    (sourceMidpointCorrection hk a w e 3 q).val (stripPoint t 1)=_
  have hvalue : (V.cell 3).val (stripPoint t 1)=V.top.eval t :=
    (RitzPk.Strip.RefinedField.top_eval V t).symm
  rw [hvalue,htop,linePolynomialOf_eval,
    sourceMidpointCorrection_value,sourceMidpointShear_top,materialStripMismatch_value]
  ring

theorem sourceMidpointCorrected_derivativeR (hk : 0 < k) (a w : ℝ) (e j : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) (x : E 2) :
    stripDerivativeR ((sourceMidpointCorrected hk a w e q V).cell j).val x=
      stripDerivativeR (V.cell j).val x-
        (a+sourceMidpointShearR w e j)*lineValue (lineDerivative q) (x 0) := by
  change directional stripDirectionR
    ((V.cell j).val-(sourceMidpointCorrection hk a w e j q).val) x=_
  rw [directional_sub _ ((totalDegree_contDiff (V.cell j).property).differentiable (by simp))
    ((totalDegree_contDiff (sourceMidpointCorrection hk a w e j q).property).differentiable (by simp))]
  change stripDerivativeR (V.cell j).val x-
    stripDerivativeR (sourceMidpointCorrection hk a w e j q).val x=_
  rw [sourceMidpointCorrection_derivativeR]

def sourceMidpointLeadingDensity (edge D : E 2) (w : ℝ) (e j : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) (x : E 2) : ℝ :=
  (((D 1+sourceMidpointShearR w e j*edge 1)*lineValue (lineDerivative q) (x 0)-
      edge 1*stripDerivativeR (V.cell j).val x)^2+
    (edge 0*stripDerivativeR (V.cell j).val x-
      (D 0+sourceMidpointShearR w e j*edge 0)*lineValue (lineDerivative q) (x 0))^2)/
    |planeCross edge D|

def sourceMidpointLeadingEnergy (edge D : E 2) (w : ℝ) (e : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) : ℝ :=
  ∑ j : Fin 4, ∫ x in RitzPk.Strip.shortCell j, sourceMidpointLeadingDensity edge D w e j q V x

theorem sourceMidpointLeadingDensity_corrected (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D≠0) (w : ℝ) (e j : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) (x : E 2) :
    sourceMidpointLeadingDensity edge D w e j q V x=
      collarGeometricHeight edge D*(lineValue (lineDerivative q) (x 0))^2+
        (collarGeometricHeight edge D)⁻¹*
          (stripDerivativeR
            ((sourceMidpointCorrected hk (collarGeometricCenter edge D) w e q V).cell j).val x)^2 := by
  have hR := sourceMidpointCorrected_derivativeR hk (collarGeometricCenter edge D)
    w e j q V x
  have hsplit : stripDerivativeR (V.cell j).val x=
      stripDerivativeR
        ((sourceMidpointCorrected hk (collarGeometricCenter edge D) w e q V).cell j).val x+
      (collarGeometricCenter edge D+sourceMidpointShearR w e j)*
        lineValue (lineDerivative q) (x 0) := by linarith
  dsimp only [sourceMidpointLeadingDensity]
  rw [hsplit]
  simpa only [sub_neg_eq_add,neg_mul] using
    collar_calibration_algebra edge D hED (-sourceMidpointShearR w e j) _ _

theorem midpoint_tangential_cell_integral {f : ℝ → ℝ} (hf : Continuous f) (j : Fin 4) :
    (∫ x in RitzPk.Strip.shortCell j, f (x 0))=
      ∫ t in Icc (0:ℝ) 1,
        (RitzPk.Strip.level j.succ t-RitzPk.Strip.level j.castSucc t)*f t := by
  have hc : Continuous (fun x : E 2 => f (x 0)) :=
    hf.comp (coordinate_contDiff 2 0).continuous
  rw [RitzPk.Strip.shortCell,RitzPk.Strip.region_integral
    (RitzPk.Strip.level_continuous _) (RitzPk.Strip.level_continuous _)
    (fun t ht => (RitzPk.Strip.level_order t ht j).1)
    (fun t ht => (RitzPk.Strip.level_order t ht j).2.2) hc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  change (∫ r in Icc (RitzPk.Strip.level j.castSucc t) (RitzPk.Strip.level j.succ t), f t)=_
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (RitzPk.Strip.level_order t ht j).2.1,
    intervalIntegral.integral_const,smul_eq_mul]

theorem midpoint_tangential_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ j : Fin 4, ∫ x in RitzPk.Strip.shortCell j, f (x 0))=∫ t in Icc (0:ℝ) 1, f t := by
  simp_rw [midpoint_tangential_cell_integral hf]
  have hi (j : Fin 4) : IntegrableOn
      (fun t => (RitzPk.Strip.level j.succ t-RitzPk.Strip.level j.castSucc t)*f t)
      (Icc (0:ℝ) 1) :=
    (((RitzPk.Strip.level_continuous _).sub (RitzPk.Strip.level_continuous _)).mul hf).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by
    simp [Fin.sum_univ_succ,RitzPk.Strip.level,RitzPk.Strip.levelBase,RitzPk.Strip.levelSlope]
    ring)

theorem midpoint_tangential_square_integral (q : totalDegreeSpace 1 k) :
    (∑ j : Fin 4, ∫ x in RitzPk.Strip.shortCell j, (lineValue q (x 0))^2)=lineL2Pair q q := by
  rw [midpoint_tangential_integral (f := fun t => (lineValue q t)^2) ((lineValue_continuous q).pow 2)]
  simp only [pow_two,lineL2Pair]
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

theorem sourceMidpointLeadingEnergy_corrected (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D≠0) (w : ℝ) (e : Fin 4)
    (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k) :
    sourceMidpointLeadingEnergy edge D w e q V=
      collarGeometricHeight edge D*lineL2Pair (lineDerivative q) (lineDerivative q)+
        (collarGeometricHeight edge D)⁻¹*
          RitzPk.Strip.refinedPair
            (sourceMidpointCorrected hk (collarGeometricCenter edge D) w e q V)
            (sourceMidpointCorrected hk (collarGeometricCenter edge D) w e q V) := by
  let W := sourceMidpointCorrected hk (collarGeometricCenter edge D) w e q V
  have hcell (j : Fin 4) :
      (∫ x in RitzPk.Strip.shortCell j, sourceMidpointLeadingDensity edge D w e j q V x)=
        collarGeometricHeight edge D*(∫ x in RitzPk.Strip.shortCell j,
          (lineValue (lineDerivative q) (x 0))^2)+
        (collarGeometricHeight edge D)⁻¹*(∫ x in RitzPk.Strip.shortCell j,
          (stripDerivativeR (W.cell j).val x)^2) := by
    have ht : IntegrableOn (fun x : E 2 => (lineValue (lineDerivative q) (x 0))^2)
        (RitzPk.Strip.shortCell j) volume := (((lineValue_continuous (lineDerivative q)).comp
      (coordinate_contDiff 2 0).continuous).pow 2).continuousOn.integrableOn_compact
        (RitzPk.Strip.shortCell_compact j)
    have hn : IntegrableOn (fun x : E 2 => (stripDerivativeR (W.cell j).val x)^2)
        (RitzPk.Strip.shortCell j) volume :=
      ((stripDerivativeR_continuous (W.cell j)).pow 2).continuousOn.integrableOn_compact
        (RitzPk.Strip.shortCell_compact j)
    simp_rw [sourceMidpointLeadingDensity_corrected hk edge D hED w e j q V]
    rw [integral_add (ht.const_mul _) (hn.const_mul _),integral_const_mul,integral_const_mul]
  unfold sourceMidpointLeadingEnergy
  simp_rw [hcell]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,midpoint_tangential_square_integral]
  simp only [RitzPk.Strip.refinedPair,RitzPk.Strip.normalDerivative,RitzPk.Strip.vertical,
    stripDerivativeR,stripDirectionR,pow_two] <;> rfl

/-- The sharp minimum survives the actual permitted midpoint modes.
Its proof is an invertible full shear correction, not degree inclusion. -/
theorem sourceMidpointLeadingEnergy_minimum (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D≠0) (w : ℝ) (e : Fin 4)
    (q d : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k)
    (htop : V.top=linePolynomialOf d) :
    collarMinimumEnergy hk edge D q d ≤ sourceMidpointLeadingEnergy edge D w e q V := by
  have hmin := RitzPk.Strip.calibrated_refined_minimum hk
    (linePolynomialOf (materialStripMismatch hk (collarGeometricCenter edge D) q d))
    (linePolynomialOf_degree _)
    (sourceMidpointCorrected hk (collarGeometricCenter edge D) w e q V)
    (sourceMidpointCorrected_top hk _ w e q d V htop)
  rw [← stripPair_eq_exactPair] at hmin
  rw [sourceMidpointLeadingEnergy_corrected hk edge D hED]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin
    (inv_nonneg.mpr (collarGeometricHeight_positive edge D hED).le))

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- Every actual full physical field supplies the refined competitor
used here, with the original raw central velocity and common constant. -/
theorem sourceMidpoint_full_leading_lower (U : R.geometry.Gauge R.traceGeometry k) :
    (∑ e : Fin 4, collarMinimumEnergy hk (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) (R.retainedRootTrace hk U e)
        (R.retainedRawCentralVelocity hk U e)) ≤
      ∑ e : Fin 4, sourceMidpointLeadingEnergy (literalCollarEdge p e)
        (literalCollarDisplacement alpha p e) (RitzPk.PlanarGeometry.cutWeight alpha p.eta) e
          (R.retainedRootTrace hk U e) (R.sourceMidpointField hk U e) := by
  apply Finset.sum_le_sum
  intro e he
  exact sourceMidpointLeadingEnergy_minimum hk _ _ (literalCollar_cross_nonzero R.positive e)
    _ e _ _ _ (R.sourceMidpointField_top hk U e)

end PhysicalModel
end RitzPk.Completion.Planar
