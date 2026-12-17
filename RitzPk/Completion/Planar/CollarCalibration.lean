import RitzPk.Completion.Planar.CollarFiniteEstimate

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ}

theorem stripPoint_coordinates (x : E 2) : stripPoint (x 0) (x 1)=x := by
  ext i
  fin_cases i <;> rfl

theorem stripDerivativeR_of_fibre (q : totalDegreeSpace 2 k) (t r a : ℝ)
    (h : HasDerivAt (fun s => q.val (stripPoint t s)) a r) :
    stripDerivativeR q.val (stripPoint t r)=a := by
  exact (RitzPk.Strip.normal_fibre_deriv (totalDegree_contDiff q.property) t r).unique h

theorem materialStripShear_fibre_deriv (a : ℝ) (i : Fin 2) (t r : ℝ) :
    HasDerivAt (fun s => ((materialStripShear a).val i).val (stripPoint t s))
      (a-collarUpperFlag i) r := by
  fin_cases i
  · change HasDerivAt (fun s => s*a) (a-0) r
    simpa only [sub_zero,one_mul] using! (hasDerivAt_id' r).mul_const a
  · have he : (fun s => ((materialStripShear a).val 1).val (stripPoint t s))=
        fun s => (a-1)*s+(1-t) := by
      funext s
      change s*a+(-1)*((s+t-1)*1)=(a-1)*s+(1-t)
      ring
    change HasDerivAt (fun s => ((materialStripShear a).val 1).val (stripPoint t s)) (a-1) r
    rw [he]
    change HasDerivAt (fun s => (a-1)*s+(1-t)) (a-1) r
    simpa only [mul_one] using! ((hasDerivAt_id' r).const_mul (a-1)).add_const (1-t)

theorem materialStripCorrection_derivativeR (hk : 0 < k) (a : ℝ)
    (p : totalDegreeSpace 1 k) (i : Fin 2) (x : E 2) :
    stripDerivativeR ((materialStripCorrection hk (materialStripShear a) p).val i).val x=
      (a-collarUpperFlag i)*lineValue (lineDerivative p) (x 0) := by
  have h : HasDerivAt
      (fun s => ((materialStripCorrection hk (materialStripShear a) p).val i).val
        (stripPoint (x 0) s))
      ((a-collarUpperFlag i)*lineValue (lineDerivative p) (x 0)) (x 1) := by
    simpa only [materialStripCorrection_value] using!
      (materialStripShear_fibre_deriv a i (x 0) (x 1)).mul_const
        (lineValue (lineDerivative p) (x 0))
  have hd := stripDerivativeR_of_fibre
    ((materialStripCorrection hk (materialStripShear a) p).val i) (x 0) (x 1) _ h
  simpa only [stripPoint_coordinates] using hd

theorem materialStripDeviation_derivativeR (hk : 0 < k) (strip : FullStripLift k)
    (a : ℝ) (p d : totalDegreeSpace 1 k) (i : Fin 2) (x : E 2) :
    stripDerivativeR ((materialStripDeviation hk strip a p d).val i).val x=
      stripDerivativeR ((strip.lift (materialStripMismatch hk a p d)).val i).val x+
      (a-collarUpperFlag i)*lineValue (lineDerivative p) (x 0) := by
  have hW := (totalDegree_contDiff
    ((strip.lift (materialStripMismatch hk a p d)).val i).property).differentiable (by simp)
  have hC := (totalDegree_contDiff
    ((materialStripCorrection hk (materialStripShear a) p).val i).property).differentiable (by simp)
  change directional stripDirectionR
    (((strip.lift (materialStripMismatch hk a p d)).val i).val+
      ((materialStripCorrection hk (materialStripShear a) p).val i).val) x=_
  rw [directional_add _ hW hC]
  change stripDerivativeR ((strip.lift (materialStripMismatch hk a p d)).val i).val x+
    stripDerivativeR ((materialStripCorrection hk (materialStripShear a) p).val i).val x=_
  rw [materialStripCorrection_derivativeR]

def collarEdgeLengthSq (edge : E 2) : ℝ := edge 0^2+edge 1^2

def collarGeometricCenter (edge D : E 2) : ℝ :=
  (edge 0*D 0+edge 1*D 1)/collarEdgeLengthSq edge

def collarGeometricHeight (edge D : E 2) : ℝ :=
  |planeCross edge D|/collarEdgeLengthSq edge

theorem collarEdgeLengthSq_positive (edge D : E 2) (hED : planeCross edge D ≠ 0) :
    0 < collarEdgeLengthSq edge := by
  by_contra h
  have hz : edge 0^2+edge 1^2 ≤ 0 := le_of_not_gt h
  have h0 : edge 0=0 := by nlinarith [sq_nonneg (edge 1)]
  have h1 : edge 1=0 := by nlinarith [sq_nonneg (edge 0)]
  exact hED (by simp [planeCross,h0,h1])

theorem collarGeometricHeight_positive (edge D : E 2) (hED : planeCross edge D ≠ 0) :
    0 < collarGeometricHeight edge D :=
  div_pos (abs_pos.mpr hED) (collarEdgeLengthSq_positive edge D hED)

/-- The Euclidean orthogonal decomposition, expressed directly in the
actual coordinates. No artificial norm is used for the physical energy. -/
theorem collar_calibration_algebra (edge D : E 2) (hED : planeCross edge D ≠ 0)
    (delta P W : ℝ) :
    (((D 1-delta*edge 1)*P-
        edge 1*(W+(collarGeometricCenter edge D-delta)*P))^2+
      (edge 0*(W+(collarGeometricCenter edge D-delta)*P)-
        (D 0-delta*edge 0)*P)^2)/|planeCross edge D|=
      collarGeometricHeight edge D*P^2+(collarGeometricHeight edge D)⁻¹*W^2 := by
  have hL := (collarEdgeLengthSq_positive edge D hED).ne'
  have hA := (abs_pos.mpr hED).ne'
  have hnum : ((D 1-delta*edge 1)*P-
        edge 1*(W+(collarGeometricCenter edge D-delta)*P))^2+
      (edge 0*(W+(collarGeometricCenter edge D-delta)*P)-
        (D 0-delta*edge 0)*P)^2=
      (planeCross edge D)^2/collarEdgeLengthSq edge*P^2+collarEdgeLengthSq edge*W^2 := by
    unfold collarGeometricCenter
    field_simp [hL]
    unfold collarEdgeLengthSq planeCross
    ring
  rw [hnum,← sq_abs (planeCross edge D)]
  unfold collarGeometricHeight
  field_simp [hL,hA]

theorem collarLeadingDensity_calibrated (hk : 0 < k) (strip : FullStripLift k)
    (edge D : E 2) (hED : planeCross edge D ≠ 0)
    (p d : totalDegreeSpace 1 k) (i : Fin 2) (x : E 2) :
    collarLeadingDensity edge D i p
      (materialStripDeviation hk strip (collarGeometricCenter edge D) p d) x=
      collarGeometricHeight edge D*(lineValue (lineDerivative p) (x 0))^2+
      (collarGeometricHeight edge D)⁻¹*
        (stripDerivativeR ((strip.lift
          (materialStripMismatch hk (collarGeometricCenter edge D) p d)).val i).val x)^2 := by
  dsimp only [collarLeadingDensity,collarLeadingCofactor]
  rw [materialStripDeviation_derivativeR]
  exact collar_calibration_algebra edge D hED (collarUpperFlag i) _ _

theorem strip_tangential_lower_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in stripCell 0, f (x 0))=∫ t in Icc (0:ℝ) 1, (1-t)*f t := by
  have hc : Continuous (fun x : E 2 => f (x 0)) :=
    hf.comp (coordinate_contDiff 2 0).continuous
  rw [stripCell_zero_eq_recovered,RitzPk.Strip.lowerTriangle,
    RitzPk.Strip.region_integral (a := fun _ => 0) (b := fun t => 1-t)
      continuous_const (continuous_const.sub continuous_id)
      (by simp) (by intro t ht; linarith [ht.1]) hc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  change (∫ r in Icc (0:ℝ) (1-t), f t)=(1-t)*f t
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1-t by linarith [ht.2]),
    intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]

theorem strip_tangential_upper_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in stripCell 1, f (x 0))=∫ t in Icc (0:ℝ) 1, t*f t := by
  have hc : Continuous (fun x : E 2 => f (x 0)) :=
    hf.comp (coordinate_contDiff 2 0).continuous
  rw [stripCell_one_eq_recovered,RitzPk.Strip.upperTriangle,
    RitzPk.Strip.region_integral (a := fun t => 1-t) (b := fun _ => 1)
      (continuous_const.sub continuous_id) continuous_const
      (by intro t ht; linarith [ht.2]) (by simp) hc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  change (∫ r in Icc (1-t) (1:ℝ), f t)=t*f t
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show 1-t ≤ (1:ℝ) by linarith [ht.1]),
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem strip_tangential_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ i : Fin 2, ∫ x in stripCell i, f (x 0))=∫ t in Icc (0:ℝ) 1, f t := by
  rw [Fin.sum_univ_two,strip_tangential_lower_integral hf,strip_tangential_upper_integral hf]
  have h0 : IntegrableOn (fun t : ℝ => (1-t)*f t) (Icc (0:ℝ) 1) :=
    (((continuous_const.sub continuous_id).mul hf).continuousOn).integrableOn_compact isCompact_Icc
  have h1 : IntegrableOn (fun t : ℝ => t*f t) (Icc (0:ℝ) 1) :=
    ((continuous_id.mul hf).continuousOn).integrableOn_compact isCompact_Icc
  rw [← integral_add h0 h1]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by ring

theorem strip_tangential_square_integral (q : totalDegreeSpace 1 k) :
    (∑ i : Fin 2, ∫ x in stripCell i, (lineValue q (x 0))^2)=lineL2Pair q q := by
  rw [strip_tangential_integral (f := fun t => (lineValue q t)^2) ((lineValue_continuous q).pow 2)]
  simp only [pow_two,lineL2Pair]
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

/-- Exact identification with the original full strip form. This is an
attained trial energy, with the full degree-k strip lift retained. -/
theorem collarLeadingEnergy_calibrated (hk : 0 < k) (strip : FullStripLift k)
    (edge D : E 2) (hED : planeCross edge D ≠ 0) (p d : totalDegreeSpace 1 k) :
    collarLeadingEnergy edge D p
      (materialStripDeviation hk strip (collarGeometricCenter edge D) p d)=
      collarGeometricHeight edge D*lineL2Pair (lineDerivative p) (lineDerivative p)+
      (collarGeometricHeight edge D)⁻¹*
        stripPair k (materialStripMismatch hk (collarGeometricCenter edge D) p d)
          (materialStripMismatch hk (collarGeometricCenter edge D) p d) := by
  let W := strip.lift (materialStripMismatch hk (collarGeometricCenter edge D) p d)
  have hcell (i : Fin 2) :
      (∫ x in stripCell i, collarLeadingDensity edge D i p
        (materialStripDeviation hk strip (collarGeometricCenter edge D) p d) x)=
      collarGeometricHeight edge D*(∫ x in stripCell i, (lineValue (lineDerivative p) (x 0))^2)+
      (collarGeometricHeight edge D)⁻¹*(∫ x in stripCell i, (stripDerivativeR (W.val i).val x)^2) := by
    have h0 : IntegrableOn (fun x : E 2 => (lineValue (lineDerivative p) (x 0))^2)
        (stripCell i) := (((lineValue_continuous (lineDerivative p)).comp
      (coordinate_contDiff 2 0).continuous).pow 2).continuousOn.integrableOn_compact (stripCell_isCompact i)
    have h1 : IntegrableOn (fun x => (stripDerivativeR (W.val i).val x)^2)
        (stripCell i) := ((stripDerivativeR_continuous (W.val i)).pow 2).continuousOn.integrableOn_compact (stripCell_isCompact i)
    simp_rw [collarLeadingDensity_calibrated hk strip edge D hED p d i]
    rw [integral_add (h0.const_mul _) (h1.const_mul _),integral_const_mul,integral_const_mul]
  unfold collarLeadingEnergy
  simp_rw [hcell]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    strip_tangential_square_integral]
  have hn : (∑ i : Fin 2, ∫ x in stripCell i, (stripDerivativeR (W.val i).val x)^2)=
      stripNormalPair W W := by
    simp only [stripNormalPair,stripDerivativeR,stripDirectionR,pow_two]
  rw [hn]
  exact congrArg (fun z => collarGeometricHeight edge D*
    lineL2Pair (lineDerivative p) (lineDerivative p)+(collarGeometricHeight edge D)⁻¹*z)
      (strip.normalPair _ _)

theorem finitePhysicalCollarTrial_energy_bound (hk : 0 < k) (strip : FullStripLift k)
    (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon ≤ 1/2)
    (p d : totalDegreeSpace 1 k) :
    let V := materialStripDeviation hk strip (collarGeometricCenter edge D) p d
    let U := finitePhysicalCollarTrial hk strip A edge D hED
      (collarGeometricCenter edge D) he (by linarith) p d
    matchedEnergy U U ≤ epsilon*(
      collarGeometricHeight edge D*lineL2Pair (lineDerivative p) (lineDerivative p)+
      (collarGeometricHeight edge D)⁻¹*
        stripPair k (materialStripMismatch hk (collarGeometricCenter edge D) p d)
          (materialStripMismatch hk (collarGeometricCenter edge D) p d)+
      epsilon*collarErrorEnergy edge D p V) := by
  dsimp only
  have h := physicalCollar_trial_energy_bound A edge D hED he he' p
    (materialStripDeviation hk strip (collarGeometricCenter edge D) p d)
  rw [collarLeadingEnergy_calibrated hk strip edge D hED] at h
  exact h

end RitzPk.Completion.Planar
