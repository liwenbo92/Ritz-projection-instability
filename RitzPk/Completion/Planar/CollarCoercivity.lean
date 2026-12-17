import RitzPk.Completion.Planar.CollarAsymptotics
import RitzPk.Completion.Planar.FiniteTrialRemainder

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ}

def stripBottomSubmodule (k : ℕ) : Submodule ℝ (StripField k) where
  carrier := {V | stripBottomZero V}
  zero_mem' := by intro t ht; rfl
  add_mem' := by
    intro V W hV hW t ht
    change (V.val 0).val (stripPoint t 0)+(W.val 0).val (stripPoint t 0)=0
    rw [hV t ht,hW t ht,add_zero]
  smul_mem' := by
    intro a V hV t ht
    change a*(V.val 0).val (stripPoint t 0)=0
    rw [hV t ht,mul_zero]

instance stripBottomSubmoduleAdd (k : ℕ) : AddCommGroup (stripBottomSubmodule k) :=
  Submodule.addCommGroup (R := ℝ) (M := StripField k) (stripBottomSubmodule k)

instance stripBottomSubmodule_finiteDimensional (k : ℕ) :
    FiniteDimensional ℝ (stripBottomSubmodule k) := by
  letI : FiniteDimensional ℝ (StripField k) := matchedLocalPk_finiteDimensional _ _
  have finite {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (U : Submodule ℝ V) : FiniteDimensional ℝ U := by infer_instance
  exact finite (V := StripField k) (stripBottomSubmodule k)

abbrev CollarFullControl (k : ℕ) := totalDegreeSpace 1 k × stripBottomSubmodule k

instance collarFullControl_finiteDimensional (k : ℕ) :
    FiniteDimensional ℝ (CollarFullControl k) := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  infer_instance

theorem stripNormalPair_nonnegative (V : StripField k) : 0 ≤ stripNormalPair V V := by
  apply Finset.sum_nonneg
  intro i hi
  exact integral_nonneg (fun _ => mul_self_nonneg _)

/-- The recovered strictness theorem concerns entire polynomial functions
on both cells, hence kills every degree-k coefficient of this full space. -/
theorem stripNormalPair_bottom_zero (V : StripField k) (hV : stripBottomZero V)
    (h : stripNormalPair V V=0) : V=0 := by
  have hr : RitzPk.Strip.normalPair (stripToRecovered V hV) (stripToRecovered V hV)=0 := by
    rw [← stripNormalPair_eq_recovered V V hV hV]
    exact h
  obtain ⟨hl,hu⟩ := RitzPk.Strip.normalPair_zero_fields (stripToRecovered V hV) hr
  apply Subtype.ext
  funext i
  apply Subtype.ext
  fin_cases i
  · exact hl
  · exact hu

def collarFullRootLinear (k : ℕ) : CollarFullControl k →ₗ[ℝ] totalDegreeSpace 1 k :=
  LinearMap.fst ℝ _ _

def collarFullFieldLinear (k : ℕ) : CollarFullControl k →ₗ[ℝ] StripField k :=
  (stripBottomSubmodule k).subtype.comp (LinearMap.snd ℝ _ _)

def collarFullTangentLinear (k : ℕ) : CollarFullControl k →ₗ[ℝ] totalDegreeSpace 2 k :=
  (horizontalPolynomialLinear k).comp
    ((lineDerivativeLinear k).comp (collarFullRootLinear k))

def collarFullDerivativeLinear (k : ℕ) (i : Fin 2) (v : E 2) :
    CollarFullControl k →ₗ[ℝ] totalDegreeSpace 2 k :=
  (trialPlaneDerivativeLinear k v).comp
    ((stripCellPolynomialLinear k i).comp (collarFullFieldLinear k))

def collarFullLeadingCofactorLinear (k : ℕ) (edge D : E 2) (i j : Fin 2) :
    CollarFullControl k →ₗ[ℝ] totalDegreeSpace 2 k :=
  let P := collarFullTangentLinear k
  let R := collarFullDerivativeLinear k i stripDirectionR
  ![(D 1-collarUpperFlag i*edge 1) • P-edge 1 • R,
    edge 0 • R-(D 0-collarUpperFlag i*edge 0) • P] j

def collarFullErrorCofactorLinear (k : ℕ) (edge D : E 2) (i j : Fin 2) :
    CollarFullControl k →ₗ[ℝ] totalDegreeSpace 2 k :=
  let T := collarFullDerivativeLinear k i stripDirectionT
  let R := collarFullDerivativeLinear k i stripDirectionR
  ![(D 1-collarUpperFlag i*edge 1) • T+(collarUpperFlag i*edge 1) • R,
    (-collarUpperFlag i*edge 0) • R-(D 0-collarUpperFlag i*edge 0) • T] j

theorem collarFullLeadingCofactorLinear_apply (edge D : E 2) (i j : Fin 2)
    (z : CollarFullControl k) (x : E 2) :
    (collarFullLeadingCofactorLinear k edge D i j z).val x=
      collarLeadingCofactor edge D i z.1 z.2.val x j := by
  fin_cases j <;> rfl

theorem collarFullErrorCofactorLinear_apply (edge D : E 2) (i j : Fin 2)
    (z : CollarFullControl k) (x : E 2) :
    (collarFullErrorCofactorLinear k edge D i j z).val x=
      collarErrorCofactor edge D i z.2.val x j := by
  fin_cases j <;> rfl

def collarFullLeadingCellAction (k : ℕ) (edge D : E 2) (i : Fin 2) :
    RealAction (CollarFullControl k) :=
  |planeCross edge D|⁻¹ •
    (pullAction (trialPlaneL2Action k i) (collarFullLeadingCofactorLinear k edge D i 0)+
      pullAction (trialPlaneL2Action k i) (collarFullLeadingCofactorLinear k edge D i 1))

def collarFullErrorCellAction (k : ℕ) (edge D : E 2) (i : Fin 2) :
    RealAction (CollarFullControl k) :=
  |planeCross edge D|⁻¹ •
    ((4:ℝ) •
      (pullAction (trialPlaneL2Action k i) (collarFullLeadingCofactorLinear k edge D i 0)+
        pullAction (trialPlaneL2Action k i) (collarFullLeadingCofactorLinear k edge D i 1))+
      (3:ℝ) •
      (pullAction (trialPlaneL2Action k i) (collarFullErrorCofactorLinear k edge D i 0)+
        pullAction (trialPlaneL2Action k i) (collarFullErrorCofactorLinear k edge D i 1)))

theorem collarFullLeadingCellAction_diagonal (edge D : E 2) (i : Fin 2)
    (z : CollarFullControl k) :
    collarFullLeadingCellAction k edge D i z z=
      ∫ x in stripCell i, collarLeadingDensity edge D i z.1 z.2.val x := by
  let a := collarFullLeadingCofactorLinear k edge D i 0 z
  let b := collarFullLeadingCofactorLinear k edge D i 1 z
  have ha := trialPlaneL2Pair_integrable i a a
  have hb := trialPlaneL2Pair_integrable i b b
  have he : (fun x => collarLeadingDensity edge D i z.1 z.2.val x)=
      fun x => (a.val x*a.val x+b.val x*b.val x)/|planeCross edge D| := by
    funext x
    dsimp only [a,b]
    simp only [collarFullLeadingCofactorLinear_apply,collarLeadingDensity,pow_two]
  rw [he,integral_div,integral_add ha hb]
  simp only [collarFullLeadingCellAction,LinearMap.smul_apply,LinearMap.add_apply,
    pullAction_apply,trialPlaneL2Action_apply,trialPlaneL2Pair,smul_eq_mul]
  change _=((∫ x in stripCell i, a.val x*a.val x)+
    (∫ x in stripCell i, b.val x*b.val x))/|planeCross edge D|
  dsimp only [a,b]
  ring

theorem collarFullErrorCellAction_diagonal (edge D : E 2) (i : Fin 2)
    (z : CollarFullControl k) :
    collarFullErrorCellAction k edge D i z z=
      ∫ x in stripCell i, collarErrorDensity edge D i z.1 z.2.val x := by
  let a := collarFullLeadingCofactorLinear k edge D i 0 z
  let b := collarFullLeadingCofactorLinear k edge D i 1 z
  let c := collarFullErrorCofactorLinear k edge D i 0 z
  let d := collarFullErrorCofactorLinear k edge D i 1 z
  have ha := trialPlaneL2Pair_integrable i a a
  have hb := trialPlaneL2Pair_integrable i b b
  have hc := trialPlaneL2Pair_integrable i c c
  have hd := trialPlaneL2Pair_integrable i d d
  have he : (fun x => collarErrorDensity edge D i z.1 z.2.val x)=
      fun x => (4*(a.val x*a.val x+b.val x*b.val x)+
        3*(c.val x*c.val x+d.val x*d.val x))/|planeCross edge D| := by
    funext x
    dsimp only [a,b,c,d]
    simp only [collarFullLeadingCofactorLinear_apply,collarFullErrorCofactorLinear_apply,
      collarErrorDensity,pow_two]
  rw [he,integral_div,
    integral_add ((Integrable.fun_add ha hb).const_mul 4) ((Integrable.fun_add hc hd).const_mul 3),
    integral_const_mul,integral_const_mul,integral_add ha hb,integral_add hc hd]
  simp only [collarFullErrorCellAction,LinearMap.smul_apply,LinearMap.add_apply,
    pullAction_apply,trialPlaneL2Action_apply,trialPlaneL2Pair,smul_eq_mul]
  change _=(4*((∫ x in stripCell i, a.val x*a.val x)+
    (∫ x in stripCell i, b.val x*b.val x))+
    3*((∫ x in stripCell i, c.val x*c.val x)+
    (∫ x in stripCell i, d.val x*d.val x)))/|planeCross edge D|
  dsimp only [a,b,c,d]
  ring

def collarFullLeadingAction (k : ℕ) (edge D : E 2) : RealAction (CollarFullControl k) :=
  ∑ i : Fin 2, collarFullLeadingCellAction k edge D i

def collarFullErrorAction (k : ℕ) (edge D : E 2) : RealAction (CollarFullControl k) :=
  ∑ i : Fin 2, collarFullErrorCellAction k edge D i

@[simp] theorem collarFullLeadingAction_diagonal (edge D : E 2) (z : CollarFullControl k) :
    collarFullLeadingAction k edge D z z=collarLeadingEnergy edge D z.1 z.2.val := by
  simp only [collarFullLeadingAction,LinearMap.sum_apply,
    collarFullLeadingCellAction_diagonal,collarLeadingEnergy]

@[simp] theorem collarFullErrorAction_diagonal (edge D : E 2) (z : CollarFullControl k) :
    collarFullErrorAction k edge D z z=collarErrorEnergy edge D z.1 z.2.val := by
  simp only [collarFullErrorAction,LinearMap.sum_apply,
    collarFullErrorCellAction_diagonal,collarErrorEnergy]

theorem collarFullLeadingAction_symmetric (edge D : E 2) :
    actionSymmetric (collarFullLeadingAction k edge D) := by
  intro z w
  simp only [collarFullLeadingAction,collarFullLeadingCellAction,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,pullAction_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact congrArg₂ (fun a b : ℝ => a+b)
    (trialPlaneL2Pair_symmetric i _ _) (trialPlaneL2Pair_symmetric i _ _)

def collarFullControlAction (k : ℕ) (edge D : E 2) : RealAction (CollarFullControl k) :=
  collarFullLeadingAction k edge D+
    pullAction (trialLineCoefficientAction k) (collarFullRootLinear k)

@[simp] theorem collarFullControlAction_diagonal (edge D : E 2) (z : CollarFullControl k) :
    collarFullControlAction k edge D z z=
      collarLeadingEnergy edge D z.1 z.2.val+coefficientSq z.1 := by
  simp only [collarFullControlAction,LinearMap.add_apply,pullAction_apply,
    collarFullLeadingAction_diagonal,trialLineCoefficientAction_diagonal] <;> rfl

theorem collarFullControlAction_symmetric (edge D : E 2) :
    actionSymmetric (collarFullControlAction k edge D) := by
  intro z w
  change collarFullLeadingAction k edge D z w+trialLineCoefficientAction k z.1 w.1=
    collarFullLeadingAction k edge D w z+trialLineCoefficientAction k w.1 z.1
  rw [collarFullLeadingAction_symmetric edge D z w]
  congr 1
  have hmul (a b : ℝ) : scalarProductAction a b = a*b := rfl
  simp only [trialLineCoefficientAction,LinearMap.sum_apply,pullAction_apply,hmul,mul_comm]

theorem collarFullControlAction_positive (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D ≠ 0) : actionPositive (collarFullControlAction k edge D) := by
  intro z hz
  rw [collarFullControlAction_diagonal]
  have hL := collarLeadingEnergy_nonnegative edge D z.1 z.2.val
  have hP := coefficientSq_nonneg z.1
  apply lt_of_le_of_ne (add_nonneg hL hP)
  intro he
  have hp0 : coefficientSq z.1=0 := by linarith
  have hp : z.1=0 := (coefficientSq_eq_zero_iff z.1).mp hp0
  have hlead : collarLeadingEnergy edge D (0 : totalDegreeSpace 1 k) z.2.val=0 := by
    rw [← hp]
    linarith
  rw [collarLeadingEnergy_corrected hk edge D hED] at hlead
  have hc : materialStripCorrected hk (collarGeometricCenter edge D)
      (0 : totalDegreeSpace 1 k) z.2.val=z.2.val := by
    have hc0 := (materialStripCorrectionLinear hk
      (materialStripShear (collarGeometricCenter edge D))).map_zero
    change materialStripCorrection hk (materialStripShear (collarGeometricCenter edge D)) 0=0 at hc0
    unfold materialStripCorrected
    rw [hc0]
    exact sub_zero (z.2.val : StripField k)
  have hd0 : lineDerivative (0 : totalDegreeSpace 1 k)=0 := (lineDerivativeLinear k).map_zero
  have hl0 : lineL2Pair (0 : totalDegreeSpace 1 k) 0=0 := by simp [lineL2Pair,lineValue]
  rw [hc,hd0,hl0,mul_zero,zero_add] at hlead
  have hn : stripNormalPair z.2.val z.2.val=0 := by
    apply mul_left_cancel₀ (inv_pos.mpr (collarGeometricHeight_positive edge D hED)).ne'
    simpa only [mul_zero] using hlead
  have hV := stripNormalPair_bottom_zero z.2.val z.2.property hn
  apply hz
  refine Prod.ext hp ?_
  exact Subtype.ext hV

def collarFullCoefficientLinear (k : ℕ) (i : Fin 2) (a : Exponent 2 k) :
    CollarFullControl k →ₗ[ℝ] ℝ where
  toFun z := (polynomialEvalEquiv 2 k).symm (z.2.val.val i) a
  map_add' z w := by
    change (polynomialEvalEquiv 2 k).symm (z.2.val.val i + w.2.val.val i) a = _
    rw [map_add, Pi.add_apply]
  map_smul' c z := by
    change (polynomialEvalEquiv 2 k).symm (c • z.2.val.val i) a = _
    rw [map_smul, Pi.smul_apply, RingHom.id_apply]

def collarFullCoefficientAction (k : ℕ) : RealAction (CollarFullControl k) :=
  pullAction (trialLineCoefficientAction k) (collarFullRootLinear k)+
    ∑ i : Fin 2, ∑ a : Exponent 2 k,
      pullAction scalarProductAction (collarFullCoefficientLinear k i a)

@[simp] theorem collarFullCoefficientAction_diagonal (z : CollarFullControl k) :
    collarFullCoefficientAction k z z=coefficientSq z.1+
      ∑ i : Fin 2, ∑ a : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm (z.2.val.val i) a)^2 := by
  simp only [collarFullCoefficientAction,LinearMap.add_apply,LinearMap.sum_apply,
    pullAction_apply,trialLineCoefficientAction_diagonal,scalarProductAction,
    collarFullCoefficientLinear,pow_two] <;> rfl

/-- C is fixed by k,edge,D before the arbitrary root polynomial, every
matched deviation, or any later epsilon. -/
theorem collarErrorEnergy_full_control (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : totalDegreeSpace 1 k) (V : StripField k),
      stripBottomZero V → collarErrorEnergy edge D p V ≤
        C*(collarLeadingEnergy edge D p V+coefficientSq p) := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := CollarFullControl k)
    (collarFullControlAction k edge D) (collarFullErrorAction k edge D)
    (collarFullControlAction_symmetric edge D) (collarFullControlAction_positive hk edge D hED)
  refine ⟨C,hC,?_⟩
  intro p V hV
  simpa only [collarFullErrorAction_diagonal,collarFullControlAction_diagonal] using!
    hbound (p,⟨V,hV⟩)

theorem collarCoefficients_full_control (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : totalDegreeSpace 1 k) (V : StripField k),
      stripBottomZero V →
      coefficientSq p+(∑ i : Fin 2, ∑ a : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm (V.val i) a)^2) ≤
        C*(collarLeadingEnergy edge D p V+coefficientSq p) := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := CollarFullControl k)
    (collarFullControlAction k edge D) (collarFullCoefficientAction k)
    (collarFullControlAction_symmetric edge D) (collarFullControlAction_positive hk edge D hED)
  refine ⟨C,hC,?_⟩
  intro p V hV
  simpa only [collarFullCoefficientAction_diagonal,collarFullControlAction_diagonal] using!
    hbound (p,⟨V,hV⟩)

/-- Absorb the actual finite-epsilon error on the complete control space.
The positive width is chosen before all root data and full fields. -/
theorem collarNormalizedEnergy_coercive (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D ≠ 0) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/2 ∧
      ∀ (epsilon : ℝ), 0 ≤ epsilon → epsilon ≤ delta →
      ∀ (p : totalDegreeSpace 1 k) (V : StripField k), stripBottomZero V →
        collarLeadingEnergy edge D p V+coefficientSq p ≤
          2*(collarNormalizedEnergy edge D epsilon p V+coefficientSq p) := by
  obtain ⟨C,hC,hbound⟩ := collarErrorEnergy_full_control hk edge D hED
  have hC0 : 0 < C := by linarith
  let delta := min (1/2 : ℝ) (1/(2*C))
  have hd : 0 < delta := lt_min (by norm_num) (div_pos zero_lt_one (by positivity))
  refine ⟨delta,hd,min_le_left _ _,?_⟩
  intro epsilon he he' p V hV
  have hehalf : epsilon ≤ 1/2 := he'.trans (min_le_left _ _)
  have heC : epsilon*C ≤ 1/2 := by
    have hx := (le_div_iff₀ (show (0:ℝ) < 2*C by positivity)).mp
      (he'.trans (min_le_right _ _))
    nlinarith
  have hcontrol := add_nonneg (collarLeadingEnergy_nonnegative edge D p V)
    (coefficientSq_nonneg p)
  have herror := mul_le_mul_of_nonneg_left (hbound p V hV) he
  have hlower := collarNormalizedEnergy_lower edge D he (by linarith) p V
  have habsorb := mul_nonneg (sub_nonneg.mpr heC) hcontrol
  nlinarith

/-- Every coefficient, including both cell bubbles and the common raw
velocity, is bounded uniformly for all sufficiently small epsilon. -/
theorem collarNormalizedEnergy_controls_coefficients (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/2 ∧
      ∀ (epsilon : ℝ), 0 ≤ epsilon → epsilon ≤ delta →
      ∀ (p : totalDegreeSpace 1 k) (V : StripField k), stripBottomZero V →
        coefficientSq p+(∑ i : Fin 2, ∑ a : Exponent 2 k,
          ((polynomialEvalEquiv 2 k).symm (V.val i) a)^2) ≤
          C*(collarNormalizedEnergy edge D epsilon p V+coefficientSq p) := by
  obtain ⟨Ccoeff,hCcoeff,hcoeff⟩ := collarCoefficients_full_control hk edge D hED
  obtain ⟨delta,hd,hdhalf,hcontrol⟩ := collarNormalizedEnergy_coercive hk edge D hED
  refine ⟨2*Ccoeff,by linarith,delta,hd,hdhalf,?_⟩
  intro epsilon he he' p V hV
  calc
    _ ≤ Ccoeff*(collarLeadingEnergy edge D p V+coefficientSq p) := hcoeff p V hV
    _ ≤ Ccoeff*(2*(collarNormalizedEnergy edge D epsilon p V+coefficientSq p)) :=
      mul_le_mul_of_nonneg_left (hcontrol epsilon he he' p V hV) (by linarith)
    _ = _ := by ring

/-- The field-dependent remainder in the exact lower/recovery estimates
can now be bounded by the actual normalized energy and fixed root data,
uniformly over all complete bottom-zero fields at these widths. -/
theorem collarNormalizedEnergy_relative_error (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/2 ∧
      ∀ (epsilon : ℝ), 0 ≤ epsilon → epsilon ≤ delta →
      ∀ (p : totalDegreeSpace 1 k) (V : StripField k), stripBottomZero V →
        |collarNormalizedEnergy edge D epsilon p V-collarLeadingEnergy edge D p V| ≤
          epsilon*C*(collarNormalizedEnergy edge D epsilon p V+coefficientSq p) := by
  obtain ⟨Cerror,hCerror,herror⟩ := collarErrorEnergy_full_control hk edge D hED
  obtain ⟨delta,hd,hdhalf,hcontrol⟩ := collarNormalizedEnergy_coercive hk edge D hED
  refine ⟨2*Cerror,by linarith,delta,hd,hdhalf,?_⟩
  intro epsilon he he' p V hV
  have hehalf : epsilon ≤ 1/2 := he'.trans hdhalf
  calc
    _ ≤ epsilon*collarErrorEnergy edge D p V :=
      collarNormalizedEnergy_abs_error edge D hED he hehalf p V
    _ ≤ epsilon*(Cerror*(collarLeadingEnergy edge D p V+coefficientSq p)) :=
      mul_le_mul_of_nonneg_left (herror p V hV) he
    _ ≤ epsilon*(Cerror*(2*(collarNormalizedEnergy edge D epsilon p V+coefficientSq p))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcontrol epsilon he he' p V hV) (by linarith)) he
    _ = _ := by ring

/-- The uniform coefficient estimate in the original physical collar
energy. The origin A is arbitrary and is chosen after the constants. -/
theorem physicalCollar_energy_controls_coefficients (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/2 ∧
      ∀ (epsilon : ℝ) (he : 0 < epsilon) (hehalf : epsilon ≤ 1/2), epsilon ≤ delta →
      ∀ (A : E 2) (p : totalDegreeSpace 1 k) (V : StripField k), stripBottomZero V →
        coefficientSq p+(∑ i : Fin 2, ∑ a : Exponent 2 k,
          ((polynomialEvalEquiv 2 k).symm (V.val i) a)^2) ≤
          C*(matchedEnergy
            (physicalCollarTransport A edge D hED he
              (by linarith) (materialStripBase p+epsilon • V))
            (physicalCollarTransport A edge D hED he
              (by linarith) (materialStripBase p+epsilon • V))/epsilon+coefficientSq p) := by
  obtain ⟨C,hC,delta,hd,hdhalf,hbound⟩ :=
    collarNormalizedEnergy_controls_coefficients hk edge D hED
  refine ⟨C,hC,delta,hd,hdhalf,?_⟩
  intro epsilon he hehalf he' A p V hV
  rw [physicalCollar_trial_energy_exact]
  have hcancel : epsilon*collarNormalizedEnergy edge D epsilon p V/epsilon=
      collarNormalizedEnergy edge D epsilon p V := by field_simp [he.ne']
  rw [hcancel]
  exact hbound epsilon he.le he' p V hV

end RitzPk.Completion.Planar
