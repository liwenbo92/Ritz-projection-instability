import RitzPk.Completion.Planar.CollarCalibration
import RitzPk.Analysis.WeakHarmonicPolynomial

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ}

theorem collarTangentialFactor_le_one {epsilon : ℝ} (he : 0 ≤ epsilon)
    (i : Fin 2) : collarTangentialFactor epsilon i ≤ 1 := by
  fin_cases i <;> simp [collarTangentialFactor,collarUpperFlag] <;> linarith

/-- The lower estimate uses positivity of the numerator and the genuine
cell factor in (0,1].  It has the same explicit error as the upper bound. -/
theorem two_squares_collar_lower (a b c d epsilon : ℝ)
    (he : 0 ≤ epsilon) (he' : epsilon < 1) (i : Fin 2) :
    (a^2+c^2)-epsilon*(4*(a^2+c^2)+3*(b^2+d^2)) ≤
      ((a+epsilon*b)^2+(c+epsilon*d)^2)/collarTangentialFactor epsilon i := by
  have hA : 0 ≤ a^2+c^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB : 0 ≤ b^2+d^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs := collarTangentialFactor_positive he' i
  have hs' := collarTangentialFactor_le_one he i
  have hsum := mul_nonneg he (add_nonneg (sq_nonneg (a+b)) (sq_nonneg (c+d)))
  have hquad := mul_nonneg (sq_nonneg epsilon) hB
  have hlower : (a^2+c^2)-epsilon*((a^2+c^2)+(b^2+d^2)) ≤
      (a+epsilon*b)^2+(c+epsilon*d)^2 := by nlinarith
  have hrelax := mul_nonneg he (add_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hA)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB))
  have hfirst : (a^2+c^2)-epsilon*(4*(a^2+c^2)+3*(b^2+d^2)) ≤
      (a+epsilon*b)^2+(c+epsilon*d)^2 := by nlinarith
  apply hfirst.trans
  apply (le_div_iff₀ hs).mpr
  have hprod := mul_nonneg (sub_nonneg.mpr hs')
    (add_nonneg (sq_nonneg (a+epsilon*b)) (sq_nonneg (c+epsilon*d)))
  nlinarith

theorem collarNormalizedDensity_lower (edge D : E 2)
    {epsilon : ℝ} (he : 0 ≤ epsilon) (he' : epsilon < 1) (i : Fin 2)
    (p : totalDegreeSpace 1 k) (V : StripField k) (x : E 2) :
    collarLeadingDensity edge D i p V x-epsilon*collarErrorDensity edge D i p V x ≤
      collarNormalizedDensity edge D epsilon i p V x := by
  have h := div_le_div_of_nonneg_right
    (two_squares_collar_lower (collarLeadingCofactor edge D i p V x 0)
      (collarErrorCofactor edge D i V x 0) (collarLeadingCofactor edge D i p V x 1)
      (collarErrorCofactor edge D i V x 1) epsilon he he' i)
    (abs_nonneg (planeCross edge D))
  simpa only [div_div,sub_div,mul_div_assoc,collarNormalizedDensity,
    collarLeadingDensity,collarErrorDensity] using h

def collarNormalizedEnergy (edge D : E 2) (epsilon : ℝ)
    (p : totalDegreeSpace 1 k) (V : StripField k) : ℝ :=
  ∑ i : Fin 2, ∫ x in stripCell i, collarNormalizedDensity edge D epsilon i p V x

/-- Exact physical equality before taking either one-sided estimate. -/
theorem physicalCollar_trial_energy_exact (A edge D : E 2)
    (hED : planeCross edge D ≠ 0) {epsilon : ℝ} (he : 0 < epsilon)
    (he' : epsilon < 1) (p : totalDegreeSpace 1 k) (V : StripField k) :
    matchedEnergy
      (physicalCollarTransport A edge D hED he he' (materialStripBase p+epsilon • V))
      (physicalCollarTransport A edge D hED he he' (materialStripBase p+epsilon • V)) =
      epsilon*collarNormalizedEnergy edge D epsilon p V := by
  rw [physicalCollarTransport_energy]
  have hcell (i : Fin 2) :
      |LinearMap.det (collarCellLinear edge D epsilon i)| *
          (∫ x in stripCell i, collarCofactorDensity edge D epsilon i
            (((materialStripBase p+epsilon • V).val i).val) x) =
        epsilon*(∫ x in stripCell i, collarNormalizedDensity edge D epsilon i p V x) := by
    rw [← integral_const_mul]
    have hexact : (fun x => |LinearMap.det (collarCellLinear edge D epsilon i)| *
        collarCofactorDensity edge D epsilon i
          (((materialStripBase p+epsilon • V).val i).val) x)=
        fun x => epsilon*collarNormalizedDensity edge D epsilon i p V x :=
      funext (collarTrial_density_exact edge D hED he he' i p V)
    rw [hexact,integral_const_mul]
  simp_rw [hcell]
  exact (Finset.mul_sum _ _ _).symm

theorem collarNormalizedEnergy_upper (edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 ≤ epsilon) (he' : epsilon ≤ 1/2)
    (p : totalDegreeSpace 1 k) (V : StripField k) :
    collarNormalizedEnergy edge D epsilon p V ≤
      collarLeadingEnergy edge D p V+epsilon*collarErrorEnergy edge D p V := by
  have hcell (i : Fin 2) :
      (∫ x in stripCell i, collarNormalizedDensity edge D epsilon i p V x) ≤
        (∫ x in stripCell i, collarLeadingDensity edge D i p V x)+
          epsilon*(∫ x in stripCell i, collarErrorDensity edge D i p V x) := by
    have hL := (collarLeadingDensity_continuous edge D i p V).continuousOn.integrableOn_compact (μ := MeasureTheory.volume) (stripCell_isCompact i)
    have hR := (collarErrorDensity_continuous edge D i p V).continuousOn.integrableOn_compact (μ := MeasureTheory.volume) (stripCell_isCompact i)
    have hN := (collarNormalizedDensity_continuous edge D epsilon i p V).continuousOn.integrableOn_compact (μ := MeasureTheory.volume) (stripCell_isCompact i)
    calc
      _ ≤ ∫ x in stripCell i, collarLeadingDensity edge D i p V x+
          epsilon*collarErrorDensity edge D i p V x :=
        integral_mono hN (hL.add (hR.const_mul epsilon))
          (collarNormalizedDensity_bound edge D hED he he' i p V)
      _ = _ := by rw [integral_add hL (hR.const_mul epsilon),integral_const_mul]
  calc
    _ ≤ ∑ i : Fin 2, ((∫ x in stripCell i, collarLeadingDensity edge D i p V x)+
        epsilon*(∫ x in stripCell i, collarErrorDensity edge D i p V x)) :=
      Finset.sum_le_sum (fun i _ => hcell i)
    _ = _ := by simp only [collarLeadingEnergy,collarErrorEnergy,
      Finset.sum_add_distrib,Finset.mul_sum]

theorem collarNormalizedEnergy_lower (edge D : E 2)
    {epsilon : ℝ} (he : 0 ≤ epsilon) (he' : epsilon < 1)
    (p : totalDegreeSpace 1 k) (V : StripField k) :
    collarLeadingEnergy edge D p V-epsilon*collarErrorEnergy edge D p V ≤
      collarNormalizedEnergy edge D epsilon p V := by
  have hcell (i : Fin 2) :
      (∫ x in stripCell i, collarLeadingDensity edge D i p V x)-
          epsilon*(∫ x in stripCell i, collarErrorDensity edge D i p V x) ≤
        (∫ x in stripCell i, collarNormalizedDensity edge D epsilon i p V x) := by
    have hL := (collarLeadingDensity_continuous edge D i p V).continuousOn.integrableOn_compact (μ := MeasureTheory.volume) (stripCell_isCompact i)
    have hR := (collarErrorDensity_continuous edge D i p V).continuousOn.integrableOn_compact (μ := MeasureTheory.volume) (stripCell_isCompact i)
    have hN := (collarNormalizedDensity_continuous edge D epsilon i p V).continuousOn.integrableOn_compact (μ := MeasureTheory.volume) (stripCell_isCompact i)
    calc
      _ = ∫ x in stripCell i, collarLeadingDensity edge D i p V x-
          epsilon*collarErrorDensity edge D i p V x := by
        rw [integral_sub hL (hR.const_mul epsilon),integral_const_mul]
      _ ≤ _ := integral_mono (hL.sub (hR.const_mul epsilon)) hN
        (collarNormalizedDensity_lower edge D he he' i p V)
  calc
    _ = ∑ i : Fin 2, ((∫ x in stripCell i, collarLeadingDensity edge D i p V x)-
        epsilon*(∫ x in stripCell i, collarErrorDensity edge D i p V x)) := by
      simp only [collarLeadingEnergy,collarErrorEnergy,Finset.sum_sub_distrib,Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hcell i)

theorem collarNormalizedEnergy_abs_error (edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 ≤ epsilon) (he' : epsilon ≤ 1/2)
    (p : totalDegreeSpace 1 k) (V : StripField k) :
    |collarNormalizedEnergy edge D epsilon p V-collarLeadingEnergy edge D p V| ≤
      epsilon*collarErrorEnergy edge D p V := by
  have hl := collarNormalizedEnergy_lower edge D he (by linarith) p V
  have hu := collarNormalizedEnergy_upper edge D hED he he' p V
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem physicalCollar_trial_normalized_error (A edge D : E 2)
    (hED : planeCross edge D ≠ 0) {epsilon : ℝ} (he : 0 < epsilon)
    (he' : epsilon ≤ 1/2) (p : totalDegreeSpace 1 k) (V : StripField k) :
    |matchedEnergy
        (physicalCollarTransport A edge D hED he (by linarith) (materialStripBase p+epsilon • V))
        (physicalCollarTransport A edge D hED he (by linarith) (materialStripBase p+epsilon • V)) /
        epsilon-collarLeadingEnergy edge D p V| ≤
      epsilon*collarErrorEnergy edge D p V := by
  rw [physicalCollar_trial_energy_exact]
  have hcancel : epsilon*collarNormalizedEnergy edge D epsilon p V/epsilon=
      collarNormalizedEnergy edge D epsilon p V := by field_simp [he.ne']
  rw [hcancel]
  exact collarNormalizedEnergy_abs_error edge D hED he.le he' p V

theorem physicalCollar_trial_energy_abs_error (A edge D : E 2)
    (hED : planeCross edge D ≠ 0) {epsilon : ℝ} (he : 0 < epsilon)
    (he' : epsilon ≤ 1/2) (p : totalDegreeSpace 1 k) (V : StripField k) :
    |matchedEnergy
        (physicalCollarTransport A edge D hED he (by linarith) (materialStripBase p+epsilon • V))
        (physicalCollarTransport A edge D hED he (by linarith) (materialStripBase p+epsilon • V))-
        epsilon*collarLeadingEnergy edge D p V| ≤
      epsilon^2*collarErrorEnergy edge D p V := by
  rw [physicalCollar_trial_energy_exact,← mul_sub,abs_mul,abs_of_pos he]
  calc
    _ ≤ epsilon*(epsilon*collarErrorEnergy edge D p V) :=
      mul_le_mul_of_nonneg_left
        (collarNormalizedEnergy_abs_error edge D hED he.le he' p V) he.le
    _ = _ := by ring

/-- Remove only the actual piecewise affine material shear.  This is an
invertible translation of the full strip field, not a polynomial truncation. -/
def materialStripCorrected (hk : 0 < k) (a : ℝ)
    (p : totalDegreeSpace 1 k) (V : StripField k) : StripField k :=
  V-materialStripCorrection hk (materialStripShear a) p

theorem materialStripCorrected_bottom (hk : 0 < k) (a : ℝ)
    (p : totalDegreeSpace 1 k) (V : StripField k) (hV : stripBottomZero V) :
    stripBottomZero (materialStripCorrected hk a p V) := by
  intro t ht
  change (V.val 0).val (stripPoint t 0)-
    ((materialStripCorrection hk (materialStripShear a) p).val 0).val (stripPoint t 0)=0
  rw [hV t ht,materialStripCorrection_value,materialStripShear_bottom]
  ring

theorem materialStripCorrected_top (hk : 0 < k) (a : ℝ)
    (p d : totalDegreeSpace 1 k) (V : StripField k) (hV : stripTop V d) :
    stripTop (materialStripCorrected hk a p V) (materialStripMismatch hk a p d) := by
  intro t ht
  change (V.val 1).val (stripPoint t 1)-
    ((materialStripCorrection hk (materialStripShear a) p).val 1).val (stripPoint t 1)=_
  rw [hV t ht,materialStripCorrection_value,materialStripShear_top,
    materialStripMismatch_value]
  ring

theorem materialStripCorrected_derivativeR (hk : 0 < k) (a : ℝ)
    (p : totalDegreeSpace 1 k) (V : StripField k) (i : Fin 2) (x : E 2) :
    stripDerivativeR ((materialStripCorrected hk a p V).val i).val x=
      stripDerivativeR (V.val i).val x-
        (a-collarUpperFlag i)*lineValue (lineDerivative p) (x 0) := by
  change directional stripDirectionR ((V.val i).val-
    ((materialStripCorrection hk (materialStripShear a) p).val i).val) x=_
  rw [directional_sub _
    ((totalDegree_contDiff (V.val i).property).differentiable (by simp))
    ((totalDegree_contDiff
      ((materialStripCorrection hk (materialStripShear a) p).val i).property).differentiable (by simp))]
  change stripDerivativeR (V.val i).val x-
    stripDerivativeR ((materialStripCorrection hk (materialStripShear a) p).val i).val x=_
  rw [materialStripCorrection_derivativeR]

/-- Calibration of the leading density for an arbitrary complete field. -/
theorem collarLeadingDensity_corrected (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D ≠ 0) (p : totalDegreeSpace 1 k) (V : StripField k)
    (i : Fin 2) (x : E 2) :
    collarLeadingDensity edge D i p V x=
      collarGeometricHeight edge D*(lineValue (lineDerivative p) (x 0))^2+
      (collarGeometricHeight edge D)⁻¹*
        (stripDerivativeR
          ((materialStripCorrected hk (collarGeometricCenter edge D) p V).val i).val x)^2 := by
  have hR := materialStripCorrected_derivativeR hk (collarGeometricCenter edge D) p V i x
  have hsplit : stripDerivativeR (V.val i).val x=
      stripDerivativeR
        ((materialStripCorrected hk (collarGeometricCenter edge D) p V).val i).val x+
      (collarGeometricCenter edge D-collarUpperFlag i)*lineValue (lineDerivative p) (x 0) := by
    linarith
  dsimp only [collarLeadingDensity,collarLeadingCofactor]
  rw [hsplit]
  exact collar_calibration_algebra edge D hED (collarUpperFlag i) _ _

theorem collarLeadingEnergy_corrected (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D ≠ 0) (p : totalDegreeSpace 1 k) (V : StripField k) :
    collarLeadingEnergy edge D p V=
      collarGeometricHeight edge D*lineL2Pair (lineDerivative p) (lineDerivative p)+
      (collarGeometricHeight edge D)⁻¹*
        stripNormalPair (materialStripCorrected hk (collarGeometricCenter edge D) p V)
          (materialStripCorrected hk (collarGeometricCenter edge D) p V) := by
  let W := materialStripCorrected hk (collarGeometricCenter edge D) p V
  have hcell (i : Fin 2) :
      (∫ x in stripCell i, collarLeadingDensity edge D i p V x)=
      collarGeometricHeight edge D*(∫ x in stripCell i, (lineValue (lineDerivative p) (x 0))^2)+
      (collarGeometricHeight edge D)⁻¹*(∫ x in stripCell i, (stripDerivativeR (W.val i).val x)^2) := by
    have h0 : IntegrableOn (fun x : E 2 => (lineValue (lineDerivative p) (x 0))^2)
        (stripCell i) := (((lineValue_continuous (lineDerivative p)).comp
      (coordinate_contDiff 2 0).continuous).pow 2).continuousOn.integrableOn_compact (μ := MeasureTheory.volume) (stripCell_isCompact i)
    have h1 : IntegrableOn (fun x => (stripDerivativeR (W.val i).val x)^2)
        (stripCell i) := ((stripDerivativeR_continuous (W.val i)).pow 2).continuousOn.integrableOn_compact (μ := MeasureTheory.volume) (stripCell_isCompact i)
    simp_rw [collarLeadingDensity_corrected hk edge D hED p V i]
    rw [integral_add (h0.const_mul _) (h1.const_mul _),integral_const_mul,integral_const_mul]
  unfold collarLeadingEnergy
  simp_rw [hcell]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    strip_tangential_square_integral]
  have hn : (∑ i : Fin 2, ∫ x in stripCell i, (stripDerivativeR (W.val i).val x)^2)=
      stripNormalPair W W := by
    simp only [stripNormalPair,stripDerivativeR,stripDirectionR,pow_two]
  rw [hn]

def collarMinimumEnergy (hk : 0 < k) (edge D : E 2)
    (p d : totalDegreeSpace 1 k) : ℝ :=
  collarGeometricHeight edge D*lineL2Pair (lineDerivative p) (lineDerivative p)+
    (collarGeometricHeight edge D)⁻¹*
      stripPair k (materialStripMismatch hk (collarGeometricCenter edge D) p d)
        (materialStripMismatch hk (collarGeometricCenter edge D) p d)

/-- The leading minimum is over all matched fields with the prescribed
complete top velocity; no ordinary-short-side restriction is needed for
this lower bound. The constructed minimizer also has the required short traces. -/
theorem collarLeadingEnergy_minimum (hk : 0 < k) (strip : FullStripLift k)
    (edge D : E 2) (hED : planeCross edge D ≠ 0)
    (p d : totalDegreeSpace 1 k) (V : StripField k)
    (hbottom : stripBottomZero V) (htop : stripTop V d) :
    collarMinimumEnergy hk edge D p d ≤ collarLeadingEnergy edge D p V := by
  have hmin := strip.minimizes (materialStripMismatch hk (collarGeometricCenter edge D) p d)
    (materialStripCorrected hk (collarGeometricCenter edge D) p V)
    (materialStripCorrected_bottom hk _ p V hbottom)
    (materialStripCorrected_top hk _ p d V htop)
  rw [strip.normalPair] at hmin
  rw [collarLeadingEnergy_corrected hk edge D hED p V]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin
    (inv_nonneg.mpr (collarGeometricHeight_positive edge D hED).le))

theorem collarLeadingEnergy_unique (hk : 0 < k) (strip : FullStripLift k)
    (edge D : E 2) (hED : planeCross edge D ≠ 0)
    (p d : totalDegreeSpace 1 k) (V : StripField k)
    (hbottom : stripBottomZero V) (htop : stripTop V d)
    (henergy : collarLeadingEnergy edge D p V=collarMinimumEnergy hk edge D p d) :
    V=materialStripDeviation hk strip (collarGeometricCenter edge D) p d := by
  rw [collarLeadingEnergy_corrected hk edge D hED p V] at henergy
  unfold collarMinimumEnergy at henergy
  have heq : stripNormalPair
      (materialStripCorrected hk (collarGeometricCenter edge D) p V)
      (materialStripCorrected hk (collarGeometricCenter edge D) p V)=
      stripPair k (materialStripMismatch hk (collarGeometricCenter edge D) p d)
        (materialStripMismatch hk (collarGeometricCenter edge D) p d) :=
    mul_left_cancel₀ (inv_pos.mpr (collarGeometricHeight_positive edge D hED)).ne'
      (add_left_cancel henergy)
  have hW := strip.unique (materialStripMismatch hk (collarGeometricCenter edge D) p d)
    (materialStripCorrected hk (collarGeometricCenter edge D) p V)
    (materialStripCorrected_bottom hk _ p V hbottom)
    (materialStripCorrected_top hk _ p d V htop) heq
  change V-materialStripCorrection hk (materialStripShear (collarGeometricCenter edge D)) p=
    strip.lift (materialStripMismatch hk (collarGeometricCenter edge D) p d) at hW
  unfold materialStripDeviation
  rw [← hW]
  abel

theorem collarLeadingEnergy_attained (hk : 0 < k) (strip : FullStripLift k)
    (edge D : E 2) (hED : planeCross edge D ≠ 0) (p d : totalDegreeSpace 1 k) :
    collarLeadingEnergy edge D p
      (materialStripDeviation hk strip (collarGeometricCenter edge D) p d)=
      collarMinimumEnergy hk edge D p d :=
  collarLeadingEnergy_calibrated hk strip edge D hED p d

theorem physicalCollar_trial_minimum_lower (hk : 0 < k) (strip : FullStripLift k)
    (A edge D : E 2) (hED : planeCross edge D ≠ 0) {epsilon : ℝ}
    (he : 0 < epsilon) (he' : epsilon < 1)
    (p d : totalDegreeSpace 1 k) (V : StripField k)
    (hbottom : stripBottomZero V) (htop : stripTop V d) :
    collarMinimumEnergy hk edge D p d-epsilon*collarErrorEnergy edge D p V ≤
      matchedEnergy
        (physicalCollarTransport A edge D hED he he' (materialStripBase p+epsilon • V))
        (physicalCollarTransport A edge D hED he he' (materialStripBase p+epsilon • V))/epsilon := by
  rw [physicalCollar_trial_energy_exact]
  have hcancel : epsilon*collarNormalizedEnergy edge D epsilon p V/epsilon=
      collarNormalizedEnergy edge D epsilon p V := by field_simp [he.ne']
  rw [hcancel]
  exact (sub_le_sub_right (collarLeadingEnergy_minimum hk strip edge D hED p d V
    hbottom htop) _).trans (collarNormalizedEnergy_lower edge D he.le he' p V)

/-- Attained sharp recovery: the coefficient of epsilon is the genuine
minimum, with the finite error measured in the original Euclidean energy. -/
theorem finitePhysicalCollarTrial_sharp_recovery (hk : 0 < k) (strip : FullStripLift k)
    (A edge D : E 2) (hED : planeCross edge D ≠ 0) {epsilon : ℝ}
    (he : 0 < epsilon) (he' : epsilon ≤ 1/2) (p d : totalDegreeSpace 1 k) :
    let V := materialStripDeviation hk strip (collarGeometricCenter edge D) p d
    let U := finitePhysicalCollarTrial hk strip A edge D hED
      (collarGeometricCenter edge D) he (by linarith) p d
    |matchedEnergy U U/epsilon-collarMinimumEnergy hk edge D p d| ≤
      epsilon*collarErrorEnergy edge D p V := by
  dsimp only
  have h := physicalCollar_trial_normalized_error A edge D hED he he' p
    (materialStripDeviation hk strip (collarGeometricCenter edge D) p d)
  rw [collarLeadingEnergy_attained hk strip edge D hED] at h
  exact h

end RitzPk.Completion.Planar
