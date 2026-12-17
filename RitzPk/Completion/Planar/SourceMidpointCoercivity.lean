import RitzPk.Completion.Planar.SourceMidpointPhysical
import RitzPk.Completion.Planar.CollarCoercivity

/-!
# Uniform full-field coercivity on the actual fixed midpoint space

The vector space below consists of every four-tuple of degree-k
polynomials with the whole bottom-zero and whole joint identities of
the recovered refined field. Its positive control action is the actual
leading energy plus the complete root coefficient norm. The inherited
normal kernel theorem kills all four polynomial functions when that
control action vanishes.

Finite-dimensional quadratic domination therefore controls the full
derivative remainder and every cell coefficient. After the geometry
edge,D,w,e is frozen, a positive width threshold is selected before any
epsilon, root polynomial or full field. No minimizing-field estimate
or desired physical asymptotic result is assumed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ}

/-- Exactly the full recovered bottom/joint relations, imposed on all
polynomial coefficients rather than on selected values or trial modes. -/
def sourceRefinedSubmodule (k : ℕ) : Submodule ℝ (Fin 4 → totalDegreeSpace 2 k) where
  carrier := {V |
    (∀ t ∈ Icc (0:ℝ) 1, (V 0).val (stripPoint t 0)=0) ∧
    ∀ (j : Fin 3) (t : ℝ), t ∈ Icc (0:ℝ) 1 →
      (V j.castSucc).val (stripPoint t (RitzPk.Strip.level j.succ.castSucc t))=
        (V j.succ).val (stripPoint t (RitzPk.Strip.level j.succ.castSucc t))}
  zero_mem' := ⟨by intro t ht; rfl,by intro j t ht; rfl⟩
  add_mem' := by
    intro V W hV hW
    constructor
    · intro t ht
      change (V 0).val (stripPoint t 0)+(W 0).val (stripPoint t 0)=0
      rw [hV.1 t ht,hW.1 t ht,add_zero]
    · intro j t ht
      change (V j.castSucc).val _+(W j.castSucc).val _=
        (V j.succ).val _+(W j.succ).val _
      rw [hV.2 j t ht,hW.2 j t ht]
  smul_mem' := by
    intro a V hV
    constructor
    · intro t ht
      change a*(V 0).val (stripPoint t 0)=0
      rw [hV.1 t ht,mul_zero]
    · intro j t ht
      change a*(V j.castSucc).val _=a*(V j.succ).val _
      rw [hV.2 j t ht]

instance sourceRefinedSubmodule_finiteDimensional (k : ℕ) :
    FiniteDimensional ℝ (sourceRefinedSubmodule k) := by
  letI := totalDegreeSpace_finiteDimensional 2 k
  infer_instance

def sourceRefinedRecovered (V : sourceRefinedSubmodule k) : RitzPk.Strip.RefinedField k where
  cell := V.val
  bottom := V.property.1
  joint := V.property.2

def sourceRefinedPack (V : RitzPk.Strip.RefinedField k) : sourceRefinedSubmodule k :=
  ⟨V.cell,V.bottom,V.joint⟩

theorem sourceRefinedRecovered_pack (V : RitzPk.Strip.RefinedField k) :
    sourceRefinedRecovered (sourceRefinedPack V)=V := by
  cases V
  rfl

theorem sourceRefinedField_ext (V W : RitzPk.Strip.RefinedField k) (h : V.cell=W.cell) : V=W := by
  cases V
  cases W
  cases h
  rfl

abbrev SourceMidpointControl (k : ℕ) := totalDegreeSpace 1 k × sourceRefinedSubmodule k

instance sourceMidpointControl_finiteDimensional (k : ℕ) :
    FiniteDimensional ℝ (SourceMidpointControl k) := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  infer_instance

def sourceMidpointL2Pair (j : Fin 4) (q r : totalDegreeSpace 2 k) : ℝ :=
  ∫ x in RitzPk.Strip.shortCell j, q.val x*r.val x

theorem sourceMidpointL2Pair_integrable (j : Fin 4) (q r : totalDegreeSpace 2 k) :
    IntegrableOn (fun x => q.val x*r.val x) (RitzPk.Strip.shortCell j) :=
  (((totalDegree_contDiff q.property).continuous.mul
    (totalDegree_contDiff r.property).continuous).continuousOn).integrableOn_compact (μ := MeasureTheory.volume) (RitzPk.Strip.shortCell_compact j)

theorem sourceMidpointL2Pair_symmetric (j : Fin 4) (q r : totalDegreeSpace 2 k) :
    sourceMidpointL2Pair j q r=sourceMidpointL2Pair j r q := by
  unfold sourceMidpointL2Pair
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => mul_comm _ _)

theorem sourceMidpointL2Pair_add_left (j : Fin 4) (q r s : totalDegreeSpace 2 k) :
    sourceMidpointL2Pair j (q+r) s=sourceMidpointL2Pair j q s+sourceMidpointL2Pair j r s := by
  unfold sourceMidpointL2Pair
  change (∫ x in RitzPk.Strip.shortCell j, (q.val x+r.val x)*s.val x)=_
  simp_rw [add_mul]
  exact integral_add (sourceMidpointL2Pair_integrable j q s)
    (sourceMidpointL2Pair_integrable j r s)

theorem sourceMidpointL2Pair_smul_left (j : Fin 4) (a : ℝ) (q r : totalDegreeSpace 2 k) :
    sourceMidpointL2Pair j (a • q) r=a*sourceMidpointL2Pair j q r := by
  unfold sourceMidpointL2Pair
  change (∫ x in RitzPk.Strip.shortCell j, (a*q.val x)*r.val x)=_
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

def sourceMidpointL2Action (k : ℕ) (j : Fin 4) : RealAction (totalDegreeSpace 2 k) where
  toFun q :=
    { toFun := sourceMidpointL2Pair j q
      map_add' r s := by
        rw [sourceMidpointL2Pair_symmetric j q (r+s),sourceMidpointL2Pair_add_left,
          sourceMidpointL2Pair_symmetric j r q,sourceMidpointL2Pair_symmetric j s q]
      map_smul' a r := by
        change sourceMidpointL2Pair j q (a • r)=a*sourceMidpointL2Pair j q r
        rw [sourceMidpointL2Pair_symmetric j q (a • r),sourceMidpointL2Pair_smul_left,
          sourceMidpointL2Pair_symmetric j r q] }
  map_add' q r := by ext s; exact sourceMidpointL2Pair_add_left j q r s
  map_smul' a q := by ext r; exact sourceMidpointL2Pair_smul_left j a q r

@[simp] theorem sourceMidpointL2Action_apply (j : Fin 4) (q r : totalDegreeSpace 2 k) :
    sourceMidpointL2Action k j q r=∫ x in RitzPk.Strip.shortCell j, q.val x*r.val x := rfl

def sourceMidpointRootLinear (k : ℕ) :
    SourceMidpointControl k →ₗ[ℝ] totalDegreeSpace 1 k := LinearMap.fst ℝ _ _

def sourceMidpointCellLinear (k : ℕ) (j : Fin 4) :
    SourceMidpointControl k →ₗ[ℝ] totalDegreeSpace 2 k where
  toFun z := z.2.val j
  map_add' z y := rfl
  map_smul' a z := rfl

def sourceMidpointTangentLinear (k : ℕ) :
    SourceMidpointControl k →ₗ[ℝ] totalDegreeSpace 2 k :=
  (horizontalPolynomialLinear k).comp
    ((lineDerivativeLinear k).comp (sourceMidpointRootLinear k))

def sourceMidpointDerivativeLinear (k : ℕ) (j : Fin 4) (v : E 2) :
    SourceMidpointControl k →ₗ[ℝ] totalDegreeSpace 2 k :=
  (trialPlaneDerivativeLinear k v).comp (sourceMidpointCellLinear k j)

def sourceMidpointLeadingCofactorLinear (k : ℕ) (edge D : E 2) (w : ℝ)
    (e j : Fin 4) (a : Fin 2) : SourceMidpointControl k →ₗ[ℝ] totalDegreeSpace 2 k :=
  let P := sourceMidpointTangentLinear k
  let R := sourceMidpointDerivativeLinear k j stripDirectionR
  ![(D 1+sourceMidpointShearR w e j*edge 1) • P-edge 1 • R,
    edge 0 • R-(D 0+sourceMidpointShearR w e j*edge 0) • P] a

def sourceMidpointErrorCofactorLinear (k : ℕ) (edge D : E 2) (w : ℝ)
    (e j : Fin 4) (a : Fin 2) : SourceMidpointControl k →ₗ[ℝ] totalDegreeSpace 2 k :=
  let T := sourceMidpointDerivativeLinear k j stripDirectionT
  let R := sourceMidpointDerivativeLinear k j stripDirectionR
  ![(D 1+sourceMidpointShearR w e j*edge 1) • T-(sourceMidpointShearT w e j*edge 1) • R,
    (sourceMidpointShearT w e j*edge 0) • R-(D 0+sourceMidpointShearR w e j*edge 0) • T] a

theorem sourceMidpointLeadingCofactorLinear_apply (edge D : E 2) (w : ℝ)
    (e j : Fin 4) (a : Fin 2) (z : SourceMidpointControl k) (x : E 2) :
    (sourceMidpointLeadingCofactorLinear k edge D w e j a z).val x=
      sourceMidpointLeadingCofactor edge D w e j z.1 (sourceRefinedRecovered z.2) x a := by
  fin_cases a <;>
    simp only [sourceMidpointLeadingCofactorLinear,sourceMidpointLeadingCofactor,
      sourceMidpointTangentLinear,sourceMidpointDerivativeLinear,
      LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      horizontalPolynomialLinear_apply] <;> rfl

theorem sourceMidpointErrorCofactorLinear_apply (edge D : E 2) (w : ℝ)
    (e j : Fin 4) (a : Fin 2) (z : SourceMidpointControl k) (x : E 2) :
    (sourceMidpointErrorCofactorLinear k edge D w e j a z).val x=
      sourceMidpointErrorCofactor edge D w e j (sourceRefinedRecovered z.2) x a := by
  fin_cases a <;>
    simp only [sourceMidpointErrorCofactorLinear,sourceMidpointErrorCofactor,
      sourceMidpointDerivativeLinear,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.smul_apply] <;> rfl

def sourceMidpointLeadingCellAction (k : ℕ) (edge D : E 2) (w : ℝ) (e j : Fin 4) :
    RealAction (SourceMidpointControl k) :=
  |planeCross edge D|⁻¹ •
    (pullAction (sourceMidpointL2Action k j) (sourceMidpointLeadingCofactorLinear k edge D w e j 0)+
      pullAction (sourceMidpointL2Action k j) (sourceMidpointLeadingCofactorLinear k edge D w e j 1))

def sourceMidpointErrorCellAction (k : ℕ) (edge D : E 2) (w : ℝ) (e j : Fin 4) :
    RealAction (SourceMidpointControl k) :=
  |planeCross edge D|⁻¹ •
    ((8:ℝ) •
      (pullAction (sourceMidpointL2Action k j) (sourceMidpointLeadingCofactorLinear k edge D w e j 0)+
        pullAction (sourceMidpointL2Action k j) (sourceMidpointLeadingCofactorLinear k edge D w e j 1))+
      (4:ℝ) •
      (pullAction (sourceMidpointL2Action k j) (sourceMidpointErrorCofactorLinear k edge D w e j 0)+
        pullAction (sourceMidpointL2Action k j) (sourceMidpointErrorCofactorLinear k edge D w e j 1)))

theorem sourceMidpointLeadingCellAction_diagonal (edge D : E 2) (w : ℝ)
    (e j : Fin 4) (z : SourceMidpointControl k) :
    sourceMidpointLeadingCellAction k edge D w e j z z=
      ∫ x in RitzPk.Strip.shortCell j,
        sourceMidpointLeadingDensity edge D w e j z.1 (sourceRefinedRecovered z.2) x := by
  let a := sourceMidpointLeadingCofactorLinear k edge D w e j 0 z
  let b := sourceMidpointLeadingCofactorLinear k edge D w e j 1 z
  have ha := sourceMidpointL2Pair_integrable j a a
  have hb := sourceMidpointL2Pair_integrable j b b
  have he : (fun x => sourceMidpointLeadingDensity edge D w e j z.1
      (sourceRefinedRecovered z.2) x)=fun x =>
        (a.val x*a.val x+b.val x*b.val x)/|planeCross edge D| := by
    funext x
    dsimp only [a,b]
    simp only [sourceMidpointLeadingCofactorLinear_apply,sourceMidpointLeadingDensity,
      sourceMidpointLeadingCofactor,pow_two]
    rfl
  rw [he,integral_div,integral_add ha hb]
  simp only [sourceMidpointLeadingCellAction,LinearMap.smul_apply,LinearMap.add_apply,
    pullAction_apply,sourceMidpointL2Action_apply,smul_eq_mul]
  change _=((∫ x in RitzPk.Strip.shortCell j, a.val x*a.val x)+
    (∫ x in RitzPk.Strip.shortCell j, b.val x*b.val x))/|planeCross edge D|
  dsimp only [a,b]
  ring

theorem sourceMidpointErrorCellAction_diagonal (edge D : E 2) (w : ℝ)
    (e j : Fin 4) (z : SourceMidpointControl k) :
    sourceMidpointErrorCellAction k edge D w e j z z=
      ∫ x in RitzPk.Strip.shortCell j,
        sourceMidpointErrorDensity edge D w e j z.1 (sourceRefinedRecovered z.2) x := by
  let a := sourceMidpointLeadingCofactorLinear k edge D w e j 0 z
  let b := sourceMidpointLeadingCofactorLinear k edge D w e j 1 z
  let c := sourceMidpointErrorCofactorLinear k edge D w e j 0 z
  let d := sourceMidpointErrorCofactorLinear k edge D w e j 1 z
  have ha := sourceMidpointL2Pair_integrable j a a
  have hb := sourceMidpointL2Pair_integrable j b b
  have hc := sourceMidpointL2Pair_integrable j c c
  have hd := sourceMidpointL2Pair_integrable j d d
  have he : (fun x => sourceMidpointErrorDensity edge D w e j z.1
      (sourceRefinedRecovered z.2) x)=fun x =>
        (8*(a.val x*a.val x+b.val x*b.val x)+
          4*(c.val x*c.val x+d.val x*d.val x))/|planeCross edge D| := by
    funext x
    dsimp only [a,b,c,d]
    simp only [sourceMidpointLeadingCofactorLinear_apply,sourceMidpointErrorCofactorLinear_apply,
      sourceMidpointErrorDensity,pow_two]
  rw [he,integral_div,
    integral_add ((Integrable.fun_add ha hb).const_mul 8) ((Integrable.fun_add hc hd).const_mul 4),
    integral_const_mul,integral_const_mul,integral_add ha hb,integral_add hc hd]
  simp only [sourceMidpointErrorCellAction,LinearMap.smul_apply,LinearMap.add_apply,
    pullAction_apply,sourceMidpointL2Action_apply,smul_eq_mul]
  change _=(8*((∫ x in RitzPk.Strip.shortCell j, a.val x*a.val x)+
    (∫ x in RitzPk.Strip.shortCell j, b.val x*b.val x))+
    4*((∫ x in RitzPk.Strip.shortCell j, c.val x*c.val x)+
    (∫ x in RitzPk.Strip.shortCell j, d.val x*d.val x)))/|planeCross edge D|
  dsimp only [a,b,c,d]
  ring

def sourceMidpointLeadingAction (k : ℕ) (edge D : E 2) (w : ℝ) (e : Fin 4) :
    RealAction (SourceMidpointControl k) := ∑ j : Fin 4, sourceMidpointLeadingCellAction k edge D w e j

def sourceMidpointErrorAction (k : ℕ) (edge D : E 2) (w : ℝ) (e : Fin 4) :
    RealAction (SourceMidpointControl k) := ∑ j : Fin 4, sourceMidpointErrorCellAction k edge D w e j

@[simp] theorem sourceMidpointLeadingAction_diagonal (edge D : E 2) (w : ℝ)
    (e : Fin 4) (z : SourceMidpointControl k) :
    sourceMidpointLeadingAction k edge D w e z z=
      sourceMidpointLeadingEnergy edge D w e z.1 (sourceRefinedRecovered z.2) := by
  simp only [sourceMidpointLeadingAction,LinearMap.sum_apply,
    sourceMidpointLeadingCellAction_diagonal,sourceMidpointLeadingEnergy]

@[simp] theorem sourceMidpointErrorAction_diagonal (edge D : E 2) (w : ℝ)
    (e : Fin 4) (z : SourceMidpointControl k) :
    sourceMidpointErrorAction k edge D w e z z=
      sourceMidpointErrorEnergy edge D w e z.1 (sourceRefinedRecovered z.2) := by
  simp only [sourceMidpointErrorAction,LinearMap.sum_apply,
    sourceMidpointErrorCellAction_diagonal,sourceMidpointErrorEnergy]

theorem sourceMidpointLeadingAction_symmetric (edge D : E 2) (w : ℝ) (e : Fin 4) :
    actionSymmetric (sourceMidpointLeadingAction k edge D w e) := by
  intro z y
  simp only [sourceMidpointLeadingAction,sourceMidpointLeadingCellAction,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,pullAction_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact congrArg₂ (fun a b : ℝ => a+b)
    (sourceMidpointL2Pair_symmetric j _ _) (sourceMidpointL2Pair_symmetric j _ _)

def sourceMidpointControlAction (k : ℕ) (edge D : E 2) (w : ℝ) (e : Fin 4) :
    RealAction (SourceMidpointControl k) :=
  sourceMidpointLeadingAction k edge D w e+
    pullAction (trialLineCoefficientAction k) (sourceMidpointRootLinear k)

@[simp] theorem sourceMidpointControlAction_diagonal (edge D : E 2) (w : ℝ)
    (e : Fin 4) (z : SourceMidpointControl k) :
    sourceMidpointControlAction k edge D w e z z=
      sourceMidpointLeadingEnergy edge D w e z.1 (sourceRefinedRecovered z.2)+coefficientSq z.1 := by
  simp only [sourceMidpointControlAction,LinearMap.add_apply,pullAction_apply,
    sourceMidpointLeadingAction_diagonal,trialLineCoefficientAction_diagonal] <;> rfl

theorem sourceMidpointControlAction_symmetric (edge D : E 2) (w : ℝ) (e : Fin 4) :
    actionSymmetric (sourceMidpointControlAction k edge D w e) := by
  intro z y
  change sourceMidpointLeadingAction k edge D w e z y+trialLineCoefficientAction k z.1 y.1=
    sourceMidpointLeadingAction k edge D w e y z+trialLineCoefficientAction k y.1 z.1
  rw [sourceMidpointLeadingAction_symmetric edge D w e z y]
  congr 1
  have hmul (a b : ℝ) : scalarProductAction a b = a*b := rfl
  simp only [trialLineCoefficientAction,LinearMap.sum_apply,pullAction_apply,hmul,mul_comm]

theorem sourceMidpointCorrected_zero_root (hk : 0 < k) (a w : ℝ) (e : Fin 4)
    (V : RitzPk.Strip.RefinedField k) :
    sourceMidpointCorrected hk a w e (0 : totalDegreeSpace 1 k) V=V := by
  apply sourceRefinedField_ext
  funext j
  change V.cell j-sourceMidpointCorrection hk a w e j (0 : totalDegreeSpace 1 k)=V.cell j
  have hzero : sourceMidpointCorrection hk a w e j (0 : totalDegreeSpace 1 k)=0 := by
    apply Subtype.ext
    funext x
    change (a*x 1+sourceMidpointShear w e j x)*
      directional (linePoint 1) (0 : E 1 → ℝ) (horizontalLinear x)=0
    simp [directional]
  rw [hzero,sub_zero]

/-- Positive on the whole four-cell space. The recovered zero-energy
kernel identifies all four entire polynomial functions, not just traces. -/
theorem sourceMidpointControlAction_positive (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D≠0) (w : ℝ) (e : Fin 4) :
    actionPositive (sourceMidpointControlAction k edge D w e) := by
  intro z hz
  rw [sourceMidpointControlAction_diagonal]
  have hL := sourceMidpointLeadingEnergy_nonnegative edge D w e z.1 (sourceRefinedRecovered z.2)
  have hP := coefficientSq_nonneg z.1
  apply lt_of_le_of_ne (add_nonneg hL hP)
  intro he
  have hp0 : coefficientSq z.1=0 := by linarith
  have hp : z.1=0 := (coefficientSq_eq_zero_iff z.1).mp hp0
  have hlead : sourceMidpointLeadingEnergy edge D w e
      (0 : totalDegreeSpace 1 k) (sourceRefinedRecovered z.2)=0 := by
    rw [← hp]
    linarith
  rw [sourceMidpointLeadingEnergy_corrected hk edge D hED,
    sourceMidpointCorrected_zero_root] at hlead
  have hd0 : lineDerivative (0 : totalDegreeSpace 1 k)=0 := (lineDerivativeLinear k).map_zero
  have hl0 : lineL2Pair (0 : totalDegreeSpace 1 k) 0=0 := by simp [lineL2Pair,lineValue]
  rw [hd0,hl0,mul_zero,zero_add] at hlead
  have hn : RitzPk.Strip.refinedPair (sourceRefinedRecovered z.2) (sourceRefinedRecovered z.2)=0 := by
    apply mul_left_cancel₀ (inv_pos.mpr (collarGeometricHeight_positive edge D hED)).ne'
    simpa only [mul_zero] using hlead
  have hfields := RitzPk.Strip.refinedPair_zero_fields (sourceRefinedRecovered z.2) hn
  apply hz
  refine Prod.ext hp ?_
  apply Subtype.ext
  funext j
  exact Subtype.ext (hfields j)

def sourceMidpointCoefficientLinear (k : ℕ) (j : Fin 4) (a : Exponent 2 k) :
    SourceMidpointControl k →ₗ[ℝ] ℝ where
  toFun z := (polynomialEvalEquiv 2 k).symm (z.2.val j) a
  map_add' z y := by
    change (polynomialEvalEquiv 2 k).symm (z.2.val j+y.2.val j) a=_
    rw [map_add,Pi.add_apply]
  map_smul' c z := by
    change (polynomialEvalEquiv 2 k).symm (c • z.2.val j) a=_
    rw [map_smul,Pi.smul_apply,RingHom.id_apply]

def sourceMidpointCoefficientAction (k : ℕ) : RealAction (SourceMidpointControl k) :=
  pullAction (trialLineCoefficientAction k) (sourceMidpointRootLinear k)+
    ∑ j : Fin 4, ∑ a : Exponent 2 k,
      pullAction scalarProductAction (sourceMidpointCoefficientLinear k j a)

@[simp] theorem sourceMidpointCoefficientAction_diagonal (z : SourceMidpointControl k) :
    sourceMidpointCoefficientAction k z z=coefficientSq z.1+
      ∑ j : Fin 4, ∑ a : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm (z.2.val j) a)^2 := by
  simp only [sourceMidpointCoefficientAction,LinearMap.add_apply,LinearMap.sum_apply,
    pullAction_apply,trialLineCoefficientAction_diagonal,scalarProductAction,
    sourceMidpointCoefficientLinear,pow_two] <;> rfl

/-- The constant is fixed before q and all four independent cell fields. -/
theorem sourceMidpointErrorEnergy_full_control (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D≠0) (w : ℝ) (e : Fin 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k),
      sourceMidpointErrorEnergy edge D w e q V ≤
        C*(sourceMidpointLeadingEnergy edge D w e q V+coefficientSq q) := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists
    (sourceMidpointControlAction k edge D w e) (sourceMidpointErrorAction k edge D w e)
    (sourceMidpointControlAction_symmetric edge D w e)
    (sourceMidpointControlAction_positive hk edge D hED w e)
  refine ⟨C,hC,?_⟩
  intro q V
  simpa only [sourceMidpointErrorAction_diagonal,sourceMidpointControlAction_diagonal,
    sourceRefinedRecovered_pack] using hbound (q,sourceRefinedPack V)

theorem sourceMidpointCoefficients_full_control (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D≠0) (w : ℝ) (e : Fin 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k),
      coefficientSq q+(∑ j : Fin 4, ∑ a : Exponent 2 k,
        ((polynomialEvalEquiv 2 k).symm (V.cell j) a)^2) ≤
        C*(sourceMidpointLeadingEnergy edge D w e q V+coefficientSq q) := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists
    (sourceMidpointControlAction k edge D w e) (sourceMidpointCoefficientAction k)
    (sourceMidpointControlAction_symmetric edge D w e)
    (sourceMidpointControlAction_positive hk edge D hED w e)
  refine ⟨C,hC,?_⟩
  intro q V
  simpa only [sourceMidpointCoefficientAction_diagonal,sourceMidpointControlAction_diagonal,
    sourceRefinedRecovered_pack] using! hbound (q,sourceRefinedPack V)

/-- The actual finite-width error is absorbed on the entire fixed space,
with delta fixed before epsilon or the field. -/
theorem sourceMidpointNormalizedEnergy_coercive (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D≠0) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (e : Fin 4) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (epsilon : ℝ), 0 ≤ epsilon → epsilon ≤ delta →
      ∀ (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k),
        sourceMidpointLeadingEnergy edge D w e q V+coefficientSq q ≤
          2*(sourceMidpointNormalizedEnergy edge D w epsilon e q V+coefficientSq q) := by
  obtain ⟨C,hC,hbound⟩ := sourceMidpointErrorEnergy_full_control hk edge D hED w e
  have hC0 : 0 < C := by linarith
  let delta := min (1/6 : ℝ) (1/(2*C))
  have hd : 0 < delta := lt_min (by norm_num) (div_pos zero_lt_one (by positivity))
  refine ⟨delta,hd,min_le_left _ _,?_⟩
  intro epsilon he he' q V
  have he6 : epsilon ≤ 1/6 := he'.trans (min_le_left _ _)
  have heC : epsilon*C ≤ 1/2 := by
    have hx := (le_div_iff₀ (show (0:ℝ) < 2*C by positivity)).mp
      (he'.trans (min_le_right _ _))
    nlinarith
  have hcontrol := add_nonneg (sourceMidpointLeadingEnergy_nonnegative edge D w e q V)
    (coefficientSq_nonneg q)
  have herror := mul_le_mul_of_nonneg_left (hbound q V) he
  have hlower := (sourceMidpointNormalizedEnergy_bounds edge D hw he he6 e q V).1
  have habsorb := mul_nonneg (sub_nonneg.mpr heC) hcontrol
  nlinarith

theorem sourceMidpointNormalizedEnergy_controls_coefficients (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D≠0) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (e : Fin 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (epsilon : ℝ), 0 ≤ epsilon → epsilon ≤ delta →
      ∀ (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k),
        coefficientSq q+(∑ j : Fin 4, ∑ a : Exponent 2 k,
          ((polynomialEvalEquiv 2 k).symm (V.cell j) a)^2) ≤
          C*(sourceMidpointNormalizedEnergy edge D w epsilon e q V+coefficientSq q) := by
  obtain ⟨Ccoeff,hCcoeff,hcoeff⟩ := sourceMidpointCoefficients_full_control hk edge D hED w e
  obtain ⟨delta,hd,hd6,hcontrol⟩ := sourceMidpointNormalizedEnergy_coercive hk edge D hED hw e
  refine ⟨2*Ccoeff,by linarith,delta,hd,hd6,?_⟩
  intro epsilon he he' q V
  calc
    _ ≤ Ccoeff*(sourceMidpointLeadingEnergy edge D w e q V+coefficientSq q) := hcoeff q V
    _ ≤ Ccoeff*(2*(sourceMidpointNormalizedEnergy edge D w epsilon e q V+coefficientSq q)) :=
      mul_le_mul_of_nonneg_left (hcontrol epsilon he he' q V) (by linarith)
    _ = _ := by ring

theorem sourceMidpointNormalizedEnergy_relative_error (hk : 0 < k) (edge D : E 2)
    (hED : planeCross edge D≠0) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (e : Fin 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (epsilon : ℝ), 0 ≤ epsilon → epsilon ≤ delta →
      ∀ (q : totalDegreeSpace 1 k) (V : RitzPk.Strip.RefinedField k),
        |sourceMidpointNormalizedEnergy edge D w epsilon e q V-
          sourceMidpointLeadingEnergy edge D w e q V| ≤
          epsilon*C*(sourceMidpointNormalizedEnergy edge D w epsilon e q V+coefficientSq q) := by
  obtain ⟨Cerror,hCerror,herror⟩ := sourceMidpointErrorEnergy_full_control hk edge D hED w e
  obtain ⟨delta,hd,hd6,hcontrol⟩ := sourceMidpointNormalizedEnergy_coercive hk edge D hED hw e
  refine ⟨2*Cerror,by linarith,delta,hd,hd6,?_⟩
  intro epsilon he he' q V
  have he6 : epsilon ≤ 1/6 := he'.trans hd6
  calc
    _ ≤ epsilon*sourceMidpointErrorEnergy edge D w e q V :=
      sourceMidpointNormalizedEnergy_error edge D hw he he6 e q V
    _ ≤ epsilon*(Cerror*(sourceMidpointLeadingEnergy edge D w e q V+coefficientSq q)) :=
      mul_le_mul_of_nonneg_left (herror q V) he
    _ ≤ epsilon*(Cerror*(2*(sourceMidpointNormalizedEnergy edge D w epsilon e q V+coefficientSq q))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcontrol epsilon he he' q V) (by linarith)) he
    _ = _ := by ring

end RitzPk.Completion.Planar
