import RitzPk.Completion.Planar.CollarEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ}

def collarUpperFlag (i : Fin 2) : ℝ := if i=0 then 0 else 1
def collarTangentialFactor (epsilon : ℝ) (i : Fin 2) : ℝ := 1-collarUpperFlag i*epsilon

theorem collarTangentialFactor_positive {epsilon : ℝ} (he : epsilon < 1) (i : Fin 2) :
    0 < collarTangentialFactor epsilon i := by
  fin_cases i <;> simp [collarTangentialFactor,collarUpperFlag] <;> linarith

def collarLeadingCofactor (edge D : E 2) (i : Fin 2) (p : totalDegreeSpace 1 k)
    (V : StripField k) (x : E 2) : Fin 2 → ℝ :=
  ![(D 1-collarUpperFlag i*edge 1)*lineValue (lineDerivative p) (x 0)-
      edge 1*stripDerivativeR (V.val i).val x,
    edge 0*stripDerivativeR (V.val i).val x-
      (D 0-collarUpperFlag i*edge 0)*lineValue (lineDerivative p) (x 0)]

def collarErrorCofactor (edge D : E 2) (i : Fin 2)
    (V : StripField k) (x : E 2) : Fin 2 → ℝ :=
  ![(D 1-collarUpperFlag i*edge 1)*stripDerivativeT (V.val i).val x+
      collarUpperFlag i*edge 1*stripDerivativeR (V.val i).val x,
    -collarUpperFlag i*edge 0*stripDerivativeR (V.val i).val x-
      (D 0-collarUpperFlag i*edge 0)*stripDerivativeT (V.val i).val x]

def collarLeadingDensity (edge D : E 2) (i : Fin 2) (p : totalDegreeSpace 1 k)
    (V : StripField k) (x : E 2) : ℝ :=
  ((collarLeadingCofactor edge D i p V x 0)^2+
    (collarLeadingCofactor edge D i p V x 1)^2)/|planeCross edge D|

def collarErrorDensity (edge D : E 2) (i : Fin 2) (p : totalDegreeSpace 1 k)
    (V : StripField k) (x : E 2) : ℝ :=
  (4*((collarLeadingCofactor edge D i p V x 0)^2+
      (collarLeadingCofactor edge D i p V x 1)^2)+
    3*((collarErrorCofactor edge D i V x 0)^2+
      (collarErrorCofactor edge D i V x 1)^2))/|planeCross edge D|

def collarNormalizedDensity (edge D : E 2) (epsilon : ℝ) (i : Fin 2)
    (p : totalDegreeSpace 1 k) (V : StripField k) (x : E 2) : ℝ :=
  (((collarLeadingCofactor edge D i p V x 0)+epsilon*(collarErrorCofactor edge D i V x 0))^2+
    ((collarLeadingCofactor edge D i p V x 1)+epsilon*(collarErrorCofactor edge D i V x 1))^2)/
      (collarTangentialFactor epsilon i*|planeCross edge D|)

theorem scaled_cofactor_identity {epsilon s d : ℝ}
    (he : 0 < epsilon) (hs : 0 < s) (hd : d ≠ 0) (a b : ℝ) :
    |epsilon*s*d| *((epsilon*a/(epsilon*s*d))^2+
      (epsilon*b/(epsilon*s*d))^2) = epsilon*((a^2+b^2)/(s*|d|)) := by
  have ha : epsilon*a/(epsilon*s*d)=a/(s*d) := by
    field_simp [he.ne',hs.ne',hd]
  have hb : epsilon*b/(epsilon*s*d)=b/(s*d) := by
    field_simp [he.ne',hs.ne',hd]
  rw [ha,hb,abs_mul,abs_mul,abs_of_pos he,abs_of_pos hs]
  simp only [div_pow,mul_pow]
  rw [← sq_abs d]
  field_simp [hs.ne',(abs_pos.mpr hd).ne']

/-- This is the exact cancellation at positive epsilon, prior to any
limit or upper bound. Its left side is the physical Jacobian density. -/
theorem collarTrial_density_exact (edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (i : Fin 2)
    (p : totalDegreeSpace 1 k) (V : StripField k) (x : E 2) :
    |LinearMap.det (collarCellLinear edge D epsilon i)| *
      collarCofactorDensity edge D epsilon i
        (((materialStripBase p+epsilon • V).val i).val) x =
      epsilon*collarNormalizedDensity edge D epsilon i p V x := by
  have hd : planeCross (collarColumnT edge epsilon i) (collarColumnR edge D epsilon i)=
      epsilon*collarTangentialFactor epsilon i*planeCross edge D := by
    rw [collarColumns_cross]
    fin_cases i <;> simp [collarTangentialFactor,collarUpperFlag]
  have hl : LinearMap.det (collarCellLinear edge D epsilon i)=
      epsilon*collarTangentialFactor epsilon i*planeCross edge D := by
    rw [collarCellLinear,planeColumns_det,hd]
  have hnum0 : (collarColumnR edge D epsilon i) 1*
        stripDerivativeT (((materialStripBase p+epsilon • V).val i).val) x-
      (collarColumnT edge epsilon i) 1*
        stripDerivativeR (((materialStripBase p+epsilon • V).val i).val) x =
      epsilon*(collarLeadingCofactor edge D i p V x 0+
        epsilon*collarErrorCofactor edge D i V x 0) := by
    rw [stripDerivativeT_trial,stripDerivativeR_trial]
    fin_cases i <;>
      simp [collarColumnR,collarColumnT,collarLeadingCofactor,collarErrorCofactor,
        collarUpperFlag,PiLp.sub_apply,PiLp.smul_apply] <;> ring
  have hnum1 : (collarColumnT edge epsilon i) 0*
        stripDerivativeR (((materialStripBase p+epsilon • V).val i).val) x-
      (collarColumnR edge D epsilon i) 0*
        stripDerivativeT (((materialStripBase p+epsilon • V).val i).val) x =
      epsilon*(collarLeadingCofactor edge D i p V x 1+
        epsilon*collarErrorCofactor edge D i V x 1) := by
    rw [stripDerivativeT_trial,stripDerivativeR_trial]
    fin_cases i <;>
      simp [collarColumnR,collarColumnT,collarLeadingCofactor,collarErrorCofactor,
        collarUpperFlag,PiLp.sub_apply,PiLp.smul_apply] <;> ring
  unfold collarCofactorDensity
  rw [hl,hnum0,hnum1,hd]
  exact scaled_cofactor_identity he (collarTangentialFactor_positive he' i) hED _ _

theorem two_squares_perturbation (a b c d epsilon : ℝ) (he : 0 ≤ epsilon) :
    (a+epsilon*b)^2+(c+epsilon*d)^2 ≤
      (1+epsilon)*(a^2+c^2)+(epsilon+epsilon^2)*(b^2+d^2) := by
  have h0 := mul_nonneg he (sq_nonneg (a-b))
  have h1 := mul_nonneg he (sq_nonneg (c-d))
  nlinarith

/-- Uniform scalar estimate for both genuine cell factors 1 and
1-epsilon. No unquantified little-o assertion is used. -/
theorem two_squares_collar_bound (a b c d epsilon : ℝ)
    (he : 0 ≤ epsilon) (he' : epsilon ≤ 1/2) (i : Fin 2) :
    ((a+epsilon*b)^2+(c+epsilon*d)^2)/collarTangentialFactor epsilon i ≤
      (a^2+c^2)+epsilon*(4*(a^2+c^2)+3*(b^2+d^2)) := by
  have hs : 0 < collarTangentialFactor epsilon i :=
    collarTangentialFactor_positive (by linarith) i
  apply (div_le_iff₀ hs).mpr
  have hexp := two_squares_perturbation a b c d epsilon he
  apply hexp.trans
  have hA : 0 ≤ a^2+c^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB : 0 ≤ b^2+d^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hi : i = 0
  · simp only [collarTangentialFactor,collarUpperFlag,if_pos hi,zero_mul,sub_zero,mul_one]
    have hq : 0 ≤ epsilon*(2-epsilon) := mul_nonneg he (by linarith)
    have ha := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) he) hA
    have hb := mul_nonneg hq hB
    nlinarith
  · simp only [collarTangentialFactor,collarUpperFlag,if_neg hi,one_mul]
    have hc : 0 ≤ 2*epsilon*(1-2*epsilon) :=
      mul_nonneg (mul_nonneg (by norm_num) he) (by linarith)
    have h := mul_nonneg hc (add_nonneg hA hB)
    nlinarith

theorem collarNormalizedDensity_bound (edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 ≤ epsilon) (he' : epsilon ≤ 1/2) (i : Fin 2)
    (p : totalDegreeSpace 1 k) (V : StripField k) (x : E 2) :
    collarNormalizedDensity edge D epsilon i p V x ≤
      collarLeadingDensity edge D i p V x+epsilon*collarErrorDensity edge D i p V x := by
  have h := div_le_div_of_nonneg_right
    (two_squares_collar_bound (collarLeadingCofactor edge D i p V x 0)
      (collarErrorCofactor edge D i V x 0) (collarLeadingCofactor edge D i p V x 1)
      (collarErrorCofactor edge D i V x 1) epsilon he he' i)
    (abs_nonneg (planeCross edge D))
  simpa only [div_div,add_div,mul_div_assoc,collarNormalizedDensity,
    collarLeadingDensity,collarErrorDensity] using h

theorem stripDerivativeT_continuous (q : totalDegreeSpace 2 k) :
    Continuous (stripDerivativeT q.val) :=
  (totalDegree_contDiff (directional_totalDegree_mem stripDirectionT q.property)).continuous

theorem stripDerivativeR_continuous (q : totalDegreeSpace 2 k) :
    Continuous (stripDerivativeR q.val) :=
  (totalDegree_contDiff (directional_totalDegree_mem stripDirectionR q.property)).continuous

theorem collarLeadingCofactor_continuous (edge D : E 2) (i j : Fin 2)
    (p : totalDegreeSpace 1 k) (V : StripField k) :
    Continuous (fun x => collarLeadingCofactor edge D i p V x j) := by
  have hp := (lineValue_continuous (lineDerivative p)).comp (coordinate_contDiff 2 0).continuous
  have hV := stripDerivativeR_continuous (V.val i)
  fin_cases j <;> dsimp [collarLeadingCofactor] <;> fun_prop

theorem collarErrorCofactor_continuous (edge D : E 2) (i j : Fin 2) (V : StripField k) :
    Continuous (fun x => collarErrorCofactor edge D i V x j) := by
  have ht := stripDerivativeT_continuous (V.val i)
  have hr := stripDerivativeR_continuous (V.val i)
  fin_cases j <;> dsimp [collarErrorCofactor] <;> fun_prop

theorem collarLeadingDensity_continuous (edge D : E 2) (i : Fin 2)
    (p : totalDegreeSpace 1 k) (V : StripField k) :
    Continuous (collarLeadingDensity edge D i p V) := by
  exact (((collarLeadingCofactor_continuous edge D i 0 p V).pow 2).add
    ((collarLeadingCofactor_continuous edge D i 1 p V).pow 2)).div_const _

theorem collarErrorDensity_continuous (edge D : E 2) (i : Fin 2)
    (p : totalDegreeSpace 1 k) (V : StripField k) :
    Continuous (collarErrorDensity edge D i p V) := by
  have h0 := collarLeadingCofactor_continuous edge D i 0 p V
  have h1 := collarLeadingCofactor_continuous edge D i 1 p V
  have h2 := collarErrorCofactor_continuous edge D i 0 V
  have h3 := collarErrorCofactor_continuous edge D i 1 V
  exact ((((h0.pow 2).add (h1.pow 2)).const_mul 4).add
    (((h2.pow 2).add (h3.pow 2)).const_mul 3)).div_const _

theorem collarNormalizedDensity_continuous (edge D : E 2) (epsilon : ℝ) (i : Fin 2)
    (p : totalDegreeSpace 1 k) (V : StripField k) :
    Continuous (collarNormalizedDensity edge D epsilon i p V) := by
  have h0 := collarLeadingCofactor_continuous edge D i 0 p V
  have h1 := collarLeadingCofactor_continuous edge D i 1 p V
  have h2 := collarErrorCofactor_continuous edge D i 0 V
  have h3 := collarErrorCofactor_continuous edge D i 1 V
  exact (((h0.add (h2.const_mul epsilon)).pow 2).add
    ((h1.add (h3.const_mul epsilon)).pow 2)).div_const _

def collarLeadingEnergy (edge D : E 2) (p : totalDegreeSpace 1 k) (V : StripField k) : ℝ :=
  ∑ i : Fin 2, ∫ x in stripCell i, collarLeadingDensity edge D i p V x

def collarErrorEnergy (edge D : E 2) (p : totalDegreeSpace 1 k) (V : StripField k) : ℝ :=
  ∑ i : Fin 2, ∫ x in stripCell i, collarErrorDensity edge D i p V x

theorem collarLeadingEnergy_nonnegative (edge D : E 2)
    (p : totalDegreeSpace 1 k) (V : StripField k) : 0 ≤ collarLeadingEnergy edge D p V := by
  apply Finset.sum_nonneg
  intro i hi
  apply integral_nonneg
  intro x
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _)

theorem collarErrorEnergy_nonnegative (edge D : E 2)
    (p : totalDegreeSpace 1 k) (V : StripField k) : 0 ≤ collarErrorEnergy edge D p V := by
  apply Finset.sum_nonneg
  intro i hi
  apply integral_nonneg
  intro x
  unfold collarErrorDensity
  positivity

/-- The original finite physical energy has an explicit finite remainder
at every fixed nondegenerate edge,D. This is already a finite-width estimate,
not only the leading formal expression or a limit of unknown minimizers. -/
theorem physicalCollar_trial_energy_bound (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon ≤ 1/2)
    (p : totalDegreeSpace 1 k) (V : StripField k) :
    matchedEnergy
      (physicalCollarTransport A edge D hED he (by linarith) (materialStripBase p+epsilon • V))
      (physicalCollarTransport A edge D hED he (by linarith) (materialStripBase p+epsilon • V)) ≤
        epsilon*(collarLeadingEnergy edge D p V+epsilon*collarErrorEnergy edge D p V) := by
  rw [physicalCollarTransport_energy]
  have hcell (i : Fin 2) :
      |LinearMap.det (collarCellLinear edge D epsilon i)| *
          (∫ x in stripCell i, collarCofactorDensity edge D epsilon i
            (((materialStripBase p+epsilon • V).val i).val) x) ≤
        epsilon*((∫ x in stripCell i, collarLeadingDensity edge D i p V x)+
          epsilon*(∫ x in stripCell i, collarErrorDensity edge D i p V x)) := by
    rw [← integral_const_mul]
    have hexact : (fun x => |LinearMap.det (collarCellLinear edge D epsilon i)| *
        collarCofactorDensity edge D epsilon i
          (((materialStripBase p+epsilon • V).val i).val) x)=
        fun x => epsilon*collarNormalizedDensity edge D epsilon i p V x :=
      funext (collarTrial_density_exact edge D hED he (by linarith) i p V)
    rw [hexact,integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ he.le
    have hL := (collarLeadingDensity_continuous edge D i p V).continuousOn.integrableOn_compact (μ := volume) (stripCell_isCompact i)
    have hR := (collarErrorDensity_continuous edge D i p V).continuousOn.integrableOn_compact (μ := volume) (stripCell_isCompact i)
    have hN := (collarNormalizedDensity_continuous edge D epsilon i p V).continuousOn.integrableOn_compact (μ := volume) (stripCell_isCompact i)
    calc
      _ ≤ ∫ x in stripCell i, collarLeadingDensity edge D i p V x+
          epsilon*collarErrorDensity edge D i p V x :=
        integral_mono hN (hL.add (hR.const_mul epsilon))
          (collarNormalizedDensity_bound edge D hED he.le he' i p V)
      _ = _ := by rw [integral_add hL (hR.const_mul epsilon),integral_const_mul]
  calc
    _ ≤ ∑ i : Fin 2, epsilon*((∫ x in stripCell i, collarLeadingDensity edge D i p V x)+
        epsilon*(∫ x in stripCell i, collarErrorDensity edge D i p V x)) :=
      Finset.sum_le_sum (fun i _ => hcell i)
    _ = _ := by
      simp only [collarLeadingEnergy,collarErrorEnergy,
        Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_assoc]

end RitzPk.Completion.Planar
