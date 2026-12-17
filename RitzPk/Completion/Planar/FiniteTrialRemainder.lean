import RitzPk.Completion.Planar.FiniteTrialLinear

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

def trialPlaneL2Pair (i : Fin 2) (p q : totalDegreeSpace 2 k) : ℝ :=
  ∫ x in stripCell i, p.val x*q.val x

theorem trialPlaneL2Pair_integrable (i : Fin 2) (p q : totalDegreeSpace 2 k) :
    IntegrableOn (fun x => p.val x*q.val x) (stripCell i) :=
  (((totalDegree_contDiff p.property).continuous.mul
    (totalDegree_contDiff q.property).continuous).continuousOn).integrableOn_compact (μ := MeasureTheory.volume) (stripCell_isCompact i)

theorem trialPlaneL2Pair_symmetric (i : Fin 2) (p q : totalDegreeSpace 2 k) :
    trialPlaneL2Pair i p q=trialPlaneL2Pair i q p := by
  unfold trialPlaneL2Pair
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => mul_comm _ _)

theorem trialPlaneL2Pair_add_left (i : Fin 2) (p q r : totalDegreeSpace 2 k) :
    trialPlaneL2Pair i (p+q) r=trialPlaneL2Pair i p r+trialPlaneL2Pair i q r := by
  unfold trialPlaneL2Pair
  change (∫ x in stripCell i, (p.val x+q.val x)*r.val x)=_
  simp_rw [add_mul]
  exact integral_add (trialPlaneL2Pair_integrable i p r)
    (trialPlaneL2Pair_integrable i q r)

theorem trialPlaneL2Pair_smul_left (i : Fin 2) (a : ℝ)
    (p q : totalDegreeSpace 2 k) :
    trialPlaneL2Pair i (a • p) q=a*trialPlaneL2Pair i p q := by
  unfold trialPlaneL2Pair
  change (∫ x in stripCell i, (a*p.val x)*q.val x)=_
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

def trialPlaneL2Action (k : ℕ) (i : Fin 2) : RealAction (totalDegreeSpace 2 k) where
  toFun p :=
    { toFun := trialPlaneL2Pair i p
      map_add' q r := by
        rw [trialPlaneL2Pair_symmetric i p (q+r),trialPlaneL2Pair_add_left,
          trialPlaneL2Pair_symmetric i q p,trialPlaneL2Pair_symmetric i r p]
      map_smul' a q := by
        change trialPlaneL2Pair i p (a • q)=a*trialPlaneL2Pair i p q
        rw [trialPlaneL2Pair_symmetric i p (a • q),trialPlaneL2Pair_smul_left,
          trialPlaneL2Pair_symmetric i q p] }
  map_add' p q := by ext r; exact trialPlaneL2Pair_add_left i p q r
  map_smul' a p := by ext q; exact trialPlaneL2Pair_smul_left i a p q

@[simp] theorem trialPlaneL2Action_apply (i : Fin 2) (p q : totalDegreeSpace 2 k) :
    trialPlaneL2Action k i p q=∫ x in stripCell i, p.val x*q.val x := rfl

def collarTrialTangentLinear (hk : 0 < k) (alpha : ℝ) (e : Fin 4) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 2 k :=
  (horizontalPolynomialLinear k).comp
    ((lineDerivativeLinear k).comp (literalCollarTraceLinear hk alpha e))

def collarTrialDerivativeLinear (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) (e : Fin 4) (i : Fin 2) (v : E 2) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 2 k :=
  (trialPlaneDerivativeLinear k v).comp
    ((stripCellPolynomialLinear k i).comp (literalCollarDeviationLinear hk strip alpha p e))

def collarLeadingCofactorLinear (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) (e : Fin 4) (i j : Fin 2) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 2 k :=
  let edge := literalCollarEdge p e
  let D := literalCollarDisplacement alpha p e
  let P := collarTrialTangentLinear hk alpha e
  let R := collarTrialDerivativeLinear hk strip alpha p e i stripDirectionR
  ![(D 1-collarUpperFlag i*edge 1) • P-edge 1 • R,
    edge 0 • R-(D 0-collarUpperFlag i*edge 0) • P] j

def collarErrorCofactorLinear (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) (e : Fin 4) (i j : Fin 2) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 2 k :=
  let edge := literalCollarEdge p e
  let D := literalCollarDisplacement alpha p e
  let T := collarTrialDerivativeLinear hk strip alpha p e i stripDirectionT
  let R := collarTrialDerivativeLinear hk strip alpha p e i stripDirectionR
  ![(D 1-collarUpperFlag i*edge 1) • T+(collarUpperFlag i*edge 1) • R,
    (-collarUpperFlag i*edge 0) • R-(D 0-collarUpperFlag i*edge 0) • T] j

theorem collarLeadingCofactorLinear_apply (hk : 0 < k) (strip : FullStripLift k)
    (p : Parameters) (e : Fin 4) (i j : Fin 2) (x : PlanarState k alpha) (y : E 2) :
    (collarLeadingCofactorLinear hk strip alpha p e i j x).val y=
      collarLeadingCofactor (literalCollarEdge p e) (literalCollarDisplacement alpha p e) i
        (literalCollarTrace hk x e) (literalCollarDeviationLinear hk strip alpha p e x) y j := by
  fin_cases j <;>
    simp only [collarLeadingCofactorLinear,collarLeadingCofactor,
      collarTrialTangentLinear,collarTrialDerivativeLinear,
      LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      literalCollarTraceLinear_apply,horizontalPolynomialLinear_apply]
  all_goals rfl

theorem collarErrorCofactorLinear_apply (hk : 0 < k) (strip : FullStripLift k)
    (p : Parameters) (e : Fin 4) (i j : Fin 2) (x : PlanarState k alpha) (y : E 2) :
    (collarErrorCofactorLinear hk strip alpha p e i j x).val y=
      collarErrorCofactor (literalCollarEdge p e) (literalCollarDisplacement alpha p e) i
        (literalCollarDeviationLinear hk strip alpha p e x) y j := by
  fin_cases j <;>
    simp only [collarErrorCofactorLinear,collarErrorCofactor,
      collarTrialDerivativeLinear,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.add_apply,LinearMap.smul_apply]
  all_goals rfl

def collarErrorCellAction (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) (e : Fin 4) (i : Fin 2) :
    RealAction (PlanarState k alpha) :=
  |planeCross (literalCollarEdge p e) (literalCollarDisplacement alpha p e)|⁻¹ •
    ((4:ℝ) •
      (pullAction (trialPlaneL2Action k i) (collarLeadingCofactorLinear hk strip alpha p e i 0)+
        pullAction (trialPlaneL2Action k i) (collarLeadingCofactorLinear hk strip alpha p e i 1))+
     (3:ℝ) •
      (pullAction (trialPlaneL2Action k i) (collarErrorCofactorLinear hk strip alpha p e i 0)+
        pullAction (trialPlaneL2Action k i) (collarErrorCofactorLinear hk strip alpha p e i 1)))

theorem collarErrorCellAction_diagonal (hk : 0 < k) (strip : FullStripLift k)
    (p : Parameters) (e : Fin 4) (i : Fin 2) (x : PlanarState k alpha) :
    collarErrorCellAction hk strip alpha p e i x x=
      ∫ y in stripCell i,
        collarErrorDensity (literalCollarEdge p e) (literalCollarDisplacement alpha p e) i
          (literalCollarTrace hk x e) (literalCollarDeviationLinear hk strip alpha p e x) y := by
  let a := collarLeadingCofactorLinear hk strip alpha p e i 0 x
  let b := collarLeadingCofactorLinear hk strip alpha p e i 1 x
  let c := collarErrorCofactorLinear hk strip alpha p e i 0 x
  let d := collarErrorCofactorLinear hk strip alpha p e i 1 x
  have ha := trialPlaneL2Pair_integrable i a a
  have hb := trialPlaneL2Pair_integrable i b b
  have hc := trialPlaneL2Pair_integrable i c c
  have hd := trialPlaneL2Pair_integrable i d d
  have he : (fun y => collarErrorDensity (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) i (literalCollarTrace hk x e)
      (literalCollarDeviationLinear hk strip alpha p e x) y)=
      fun y => (4*(a.val y*a.val y+b.val y*b.val y)+
        3*(c.val y*c.val y+d.val y*d.val y))/
          |planeCross (literalCollarEdge p e) (literalCollarDisplacement alpha p e)| := by
    funext y
    dsimp only [a,b,c,d]
    simp only [collarLeadingCofactorLinear_apply,collarErrorCofactorLinear_apply,
      collarErrorDensity,pow_two]
  rw [he,integral_div,
    integral_add ((Integrable.fun_add ha hb).const_mul 4) ((Integrable.fun_add hc hd).const_mul 3),
    integral_const_mul,integral_const_mul,integral_add ha hb,integral_add hc hd]
  simp only [collarErrorCellAction,LinearMap.smul_apply,LinearMap.add_apply,
    pullAction_apply,trialPlaneL2Action_apply,trialPlaneL2Pair,smul_eq_mul]
  change _=(4*((∫ y in stripCell i, a.val y*a.val y)+
    (∫ y in stripCell i, b.val y*b.val y))+
    3*((∫ y in stripCell i, c.val y*c.val y)+
    (∫ y in stripCell i, d.val y*d.val y)))/_
  dsimp only [a,b,c,d]
  ring

def literalCollarErrorAction (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) : RealAction (PlanarState k alpha) :=
  ∑ e : Fin 4, ∑ i : Fin 2, collarErrorCellAction hk strip alpha p e i

@[simp] theorem literalCollarErrorAction_diagonal (hk : 0 < k) (strip : FullStripLift k)
    (p : Parameters) (x : PlanarState k alpha) :
    literalCollarErrorAction hk strip alpha p x x=literalCollarError hk strip alpha p x := by
  simp only [literalCollarErrorAction,LinearMap.sum_apply,collarErrorCellAction_diagonal,
    literalCollarDeviationLinear_apply,literalCollarError,collarErrorEnergy]

def normalizedLiteralCollarErrorAction (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) : RealAction (PlanarState k alpha) :=
  p.u • pullAction (literalCollarErrorAction hk strip alpha p) (shortScaleInv p.u)

@[simp] theorem normalizedLiteralCollarErrorAction_diagonal (hk : 0 < k)
    (strip : FullStripLift k) (p : Parameters) (x : PlanarState k alpha) :
    normalizedLiteralCollarErrorAction hk strip alpha p x x=
      normalizedLiteralCollarError hk strip alpha p x := by
  simp only [normalizedLiteralCollarErrorAction,LinearMap.smul_apply,pullAction_apply,
    literalCollarErrorAction_diagonal,smul_eq_mul,normalizedLiteralCollarError]

theorem trialStateCoefficientAction_symmetric :
    actionSymmetric (trialStateCoefficientAction k alpha) := by
  intro x y
  have hmul (a b : ℝ) : scalarProductAction a b = a*b := rfl
  simp only [trialStateCoefficientAction,trialLineCoefficientAction,
    LinearMap.add_apply,LinearMap.sum_apply,pullAction_apply,hmul,mul_comm]

theorem trialStateCoefficientAction_positive :
    actionPositive (trialStateCoefficientAction k alpha) := by
  intro x hx
  rw [trialStateCoefficientAction_diagonal]
  exact stateSq_positive x hx

/-- The finite remainder contains no zeta or epsilon.  This exact
identity prevents selecting its bound after the final width choice. -/
theorem normalizedLiteralCollarError_parameter_independence (hk : 0 < k)
    (strip : FullStripLift k) (p q : Parameters)
    (hu : p.u=q.u) (heta : p.eta=q.eta) (x : PlanarState k alpha) :
    normalizedLiteralCollarError hk strip alpha p x=
      normalizedLiteralCollarError hk strip alpha q x := by
  rcases p with ⟨u,eta,zeta,epsilon⟩
  rcases q with ⟨u',eta',zeta',epsilon'⟩
  dsimp only at hu heta
  subst u'
  subst eta'
  rfl

/-- One constant controls the actual error for every full state and
every later zeta/epsilon choice. No positivity of the reference tuple
with zero final parameters is required to define this polynomial action. -/
theorem normalizedLiteralCollarError_uniform_bound (hk : 0 < k)
    (strip : FullStripLift k) (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ x : PlanarState k alpha,
        normalizedLiteralCollarError hk strip alpha p x ≤ C*stateSq x := by
  let q : Parameters := ⟨u,eta,0,0⟩
  obtain ⟨C,hC,hbound⟩ := action_domination_exists
    (trialStateCoefficientAction k alpha)
    (normalizedLiteralCollarErrorAction hk strip alpha q)
    trialStateCoefficientAction_symmetric trialStateCoefficientAction_positive
  refine ⟨C,hC,?_⟩
  intro p hu heta x
  rw [normalizedLiteralCollarError_parameter_independence hk strip p q hu heta]
  simpa only [normalizedLiteralCollarErrorAction_diagonal,
    trialStateCoefficientAction_diagonal] using hbound x

/-- The original physical energy on the ten retained cells now has an
all-state finite remainder with its coefficient fixed before epsilon. -/
theorem normalizedRetainedCollarEnergy_uniform_bound (hk : 0 < k)
    (strip : FullStripLift k) (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, ∀ hp : Positive alpha p,
      p.u=u → p.eta=eta → p.epsilon ≤ 1/4 → ∀ x : PlanarState k alpha,
      normalizedRetainedCollarEnergy hk strip hp x ≤
        2*p.epsilon*normalizedPhysicalTrialLeadingCost hk p x+
          2*C*p.epsilon^2*stateSq x := by
  obtain ⟨C,hC,hbound⟩ := normalizedLiteralCollarError_uniform_bound hk strip alpha u eta
  refine ⟨C,hC,?_⟩
  intro p hp hu heta he x
  have h := normalizedRetainedCollarEnergy_bound hk strip hp he x
  have herror := mul_le_mul_of_nonneg_left (hbound p hu heta x)
    (by positivity : 0 ≤ 2*p.epsilon^2)
  nlinarith [h,herror]

end RitzPk.Completion.Planar
