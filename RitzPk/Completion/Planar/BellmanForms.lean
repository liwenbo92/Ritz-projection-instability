import RitzPk.Completion.Planar.Controls

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators

variable {k : ℕ} {alpha : ℝ}

def lineDerivativeLinear (k : ℕ) : Module.End ℝ (totalDegreeSpace 1 k) where
  toFun := lineDerivative
  map_add' q r := Subtype.ext (directional_add (linePoint 1)
    ((totalDegree_contDiff q.property).differentiable (by simp))
    ((totalDegree_contDiff r.property).differentiable (by simp)))
  map_smul' a q := Subtype.ext (directional_smul (linePoint 1) a
    ((totalDegree_contDiff q.property).differentiable (by simp)))

def lineEulerLinear (hk : 0 < k) : Module.End ℝ (totalDegreeSpace 1 k) where
  toFun := lineEuler hk
  map_add' q r := by
    apply Subtype.ext
    funext x
    have h := congrArg (fun p : totalDegreeSpace 1 k => p.val x)
      ((lineDerivativeLinear k).map_add q r)
    change x 0 * directional (linePoint 1) (q.val+r.val) x =
      x 0 * directional (linePoint 1) q.val x + x 0 * directional (linePoint 1) r.val x
    change directional (linePoint 1) (q.val+r.val) x =
      directional (linePoint 1) q.val x + directional (linePoint 1) r.val x at h
    rw [h, mul_add]
  map_smul' a q := by
    apply Subtype.ext
    funext x
    have h := congrArg (fun p : totalDegreeSpace 1 k => p.val x)
      ((lineDerivativeLinear k).map_smul a q)
    change x 0 * directional (linePoint 1) (a • q.val) x =
      a * (x 0 * directional (linePoint 1) q.val x)
    change directional (linePoint 1) (a • q.val) x =
      a * directional (linePoint 1) q.val x at h
    rw [h]
    ring

def characteristicLinear (hk : 0 < k) (alpha : ℝ) :
    Module.End ℝ (totalDegreeSpace 1 k) :=
  -(lineEulerLinear hk-alpha • lineDerivativeLinear k)

@[simp] theorem characteristicLinear_apply (hk : 0 < k) (alpha : ℝ)
    (q : totalDegreeSpace 1 k) :
    characteristicLinear hk alpha q = characteristicVelocity hk alpha q := rfl

def stateBlockLinear (k : ℕ) (alpha : ℝ) (block : Fin 4) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun x := ![x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val] block
  map_add' x y := by fin_cases block <;> rfl
  map_smul' a x := by fin_cases block <;> rfl

abbrev FullPair (k : ℕ) (alpha : ℝ) := PlanarState k alpha × PlanarState k alpha

def pairState (k : ℕ) (alpha : ℝ) : FullPair k alpha →ₗ[ℝ] PlanarState k alpha :=
  LinearMap.fst ℝ _ _

def pairVelocity (k : ℕ) (alpha : ℝ) : FullPair k alpha →ₗ[ℝ] PlanarState k alpha :=
  LinearMap.snd ℝ _ _

def characteristicConstraint (hk : 0 < k) (alpha : ℝ) :
    FullPair k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (stateBlockLinear k alpha 0).comp (pairVelocity k alpha) -
    (characteristicLinear hk alpha).comp
      ((stateBlockLinear k alpha 0).comp (pairState k alpha))

/-- The complete limiting legal space, rather than a chosen control
graph.  Its state projection is not assumed to have a null section. -/
def legalPairs (hk : 0 < k) (alpha : ℝ) : Submodule ℝ (FullPair k alpha) :=
  LinearMap.ker (characteristicConstraint hk alpha)

/-- The additive group induced by the full product, with the ambient space explicit. -/
instance legalPairsAddCommGroup (hk : 0 < k) (alpha : ℝ) : AddCommGroup (legalPairs hk alpha) :=
  Submodule.addCommGroup (R := ℝ) (M := FullPair k alpha) (legalPairs hk alpha)

theorem mem_legalPairs (hk : 0 < k) (x v : PlanarState k alpha) :
    (x,v) ∈ legalPairs hk alpha ↔ LegalVelocity hk x v := by
  change (v.1.val-characteristicVelocity hk alpha x.1.val = 0) ↔
    v.1.val = characteristicVelocity hk alpha x.1.val
  exact sub_eq_zero

def legalState (hk : 0 < k) (alpha : ℝ) :
    legalPairs hk alpha →ₗ[ℝ] PlanarState k alpha :=
  (pairState k alpha).comp (legalPairs hk alpha).subtype

def legalVelocity (hk : 0 < k) (alpha : ℝ) :
    legalPairs hk alpha →ₗ[ℝ] PlanarState k alpha :=
  (pairVelocity k alpha).comp (legalPairs hk alpha).subtype

theorem legalPair_equation (hk : 0 < k) (w : legalPairs hk alpha) :
    LegalVelocity hk (legalState hk alpha w) (legalVelocity hk alpha w) :=
  (mem_legalPairs hk w.val.1 w.val.2).mp w.property

def lineConstantLinear (k : ℕ) : ℝ →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun := lineConstant k
  map_add' a b := rfl
  map_smul' a b := rfl

def longFLinear (hk : 0 < k) (alpha : ℝ) :
    FullPair k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (stateBlockLinear k alpha 1).comp (pairVelocity k alpha) +
    (lineEulerLinear hk).comp ((stateBlockLinear k alpha 1).comp (pairState k alpha))

def longGLinear (hk : 0 < k) (alpha : ℝ) :
    FullPair k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (stateBlockLinear k alpha 2).comp (pairVelocity k alpha) +
    (lineEulerLinear hk).comp ((stateBlockLinear k alpha 2).comp (pairState k alpha)) +
      (lineConstantLinear k).comp (alpha • (lineEval k 0).comp
        ((lineDerivativeLinear k).comp
          ((stateBlockLinear k alpha 0).comp (pairState k alpha))))

def shortVelocityLinear (hk : 0 < k) (alpha : ℝ) :
    FullPair k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (stateBlockLinear k alpha 3).comp (pairVelocity k alpha) +
    (lineEulerLinear hk).comp ((stateBlockLinear k alpha 3).comp (pairState k alpha))

def shortDerivativeLinear (k : ℕ) (alpha : ℝ) :
    FullPair k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (lineDerivativeLinear k).comp ((stateBlockLinear k alpha 3).comp (pairState k alpha))

@[simp] theorem longFLinear_apply (hk : 0 < k) (x v : PlanarState k alpha) :
    longFLinear hk alpha (x,v) = longF hk x v := rfl

@[simp] theorem longGLinear_apply (hk : 0 < k) (x v : PlanarState k alpha) :
    longGLinear hk alpha (x,v) = longG hk x v := rfl

@[simp] theorem shortVelocityLinear_apply (hk : 0 < k) (x v : PlanarState k alpha) :
    shortVelocityLinear hk alpha (x,v) = shortVelocity hk x v := rfl

def lineL2Pair (q r : totalDegreeSpace 1 k) : ℝ :=
  ∫ t in (0:ℝ)..1, lineValue q t * lineValue r t

theorem lineL2Pair_symm (q r : totalDegreeSpace 1 k) : lineL2Pair q r = lineL2Pair r q := by
  simp only [lineL2Pair, mul_comm]

theorem lineL2Pair_add_left (p q r : totalDegreeSpace 1 k) :
    lineL2Pair (p+q) r = lineL2Pair p r+lineL2Pair q r := by
  unfold lineL2Pair
  change (∫ t in (0:ℝ)..1, (lineValue p t+lineValue q t)*lineValue r t) = _
  simp_rw [add_mul]
  exact intervalIntegral.integral_add
    (((lineValue_continuous p).mul (lineValue_continuous r)).intervalIntegrable 0 1)
    (((lineValue_continuous q).mul (lineValue_continuous r)).intervalIntegrable 0 1)

theorem lineL2Pair_smul_left (a : ℝ) (q r : totalDegreeSpace 1 k) :
    lineL2Pair (a • q) r = a*lineL2Pair q r := by
  unfold lineL2Pair
  change (∫ t in (0:ℝ)..1, (a*lineValue q t)*lineValue r t) = _
  simp_rw [mul_assoc]
  exact intervalIntegral.integral_const_mul a _

def lineL2Action (k : ℕ) : RealAction (totalDegreeSpace 1 k) where
  toFun q :=
    { toFun := lineL2Pair q
      map_add' r s := by
        rw [lineL2Pair_symm q (r+s),lineL2Pair_add_left,lineL2Pair_symm r q,
          lineL2Pair_symm s q]
      map_smul' a r := by
        change lineL2Pair q (a • r) = a*lineL2Pair q r
        rw [lineL2Pair_symm q (a • r),lineL2Pair_smul_left,lineL2Pair_symm r q] }
  map_add' p q := by ext r; exact lineL2Pair_add_left p q r
  map_smul' a q := by ext r; exact lineL2Pair_smul_left a q r

def lineTopLinear (k : ℕ) : totalDegreeSpace 1 k →ₗ[ℝ] ℝ where
  toFun := lineTopCoefficient k
  map_add' p q := by simp only [lineTopCoefficient,map_add,Pi.add_apply]
  map_smul' a p := by simp only [lineTopCoefficient,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

def scalarProductAction : RealAction ℝ where
  toFun a :=
    { toFun := fun b => a*b
      map_add' b c := by ring
      map_smul' b c := by change a*(b*c)=b*(a*c); ring }
  map_add' a b := by apply LinearMap.ext; intro c; change (a+b)*c=a*c+b*c; ring
  map_smul' a b := by apply LinearMap.ext; intro c; change (a*b)*c=a*(b*c); ring

def stripAction (k : ℕ) : RealAction (totalDegreeSpace 1 k) :=
  lineL2Action k + stripCoefficient k • pullAction scalarProductAction (lineTopLinear k)

@[simp] theorem stripAction_apply (q r : totalDegreeSpace 1 k) :
    stripAction k q r = stripPair k q r := by
  change lineL2Pair q r+stripCoefficient k*(lineTopCoefficient k q*lineTopCoefficient k r) = _
  unfold lineL2Pair stripPair
  ring

theorem stripAction_symmetric (k : ℕ) : actionSymmetric (stripAction k) := by
  intro q r
  simpa only [stripAction_apply] using stripPair_symmetric q r

/-- Polarization of the entire physical running cost on all state and
velocity pairs; legality is imposed only by subsequent restriction. -/
def fullRunningAction (hk : 0 < k) (alpha : ℝ) : RealAction (FullPair k alpha) :=
  planarA alpha • pullAction (stripAction k) (longGLinear hk alpha) +
    planarB alpha • pullAction (stripAction k) (longGLinear hk alpha-longFLinear hk alpha) +
    (1-alpha) • pullAction (lineL2Action k) (shortDerivativeLinear k alpha) +
    (1-alpha)⁻¹ • pullAction (stripAction k) (shortVelocityLinear hk alpha)

@[simp] theorem fullRunningAction_diagonal (hk : 0 < k) (x v : PlanarState k alpha) :
    fullRunningAction hk alpha (x,v) (x,v) = runningCost hk x v := by
  simp only [fullRunningAction, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, pullAction_apply, LinearMap.sub_apply, longGLinear_apply,
    longFLinear_apply, shortVelocityLinear_apply, stripAction_apply]
  rfl

theorem fullRunningAction_symmetric (hk : 0 < k) (alpha : ℝ) :
    actionSymmetric (fullRunningAction hk alpha) := by
  intro w z
  simp only [fullRunningAction,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,pullAction_apply,stripAction_apply]
  rw [stripPair_symmetric (longGLinear hk alpha w),
    stripPair_symmetric ((longGLinear hk alpha-longFLinear hk alpha) w),
    stripPair_symmetric (shortVelocityLinear hk alpha w)]
  change _ + (1-alpha)*lineL2Pair (shortDerivativeLinear k alpha w)
      (shortDerivativeLinear k alpha z) + _ = _
  rw [lineL2Pair_symm]
  rfl

def legalRunningAction (hk : 0 < k) (alpha : ℝ) : RealAction (legalPairs hk alpha) :=
  pullAction (fullRunningAction hk alpha) (legalPairs hk alpha).subtype

@[simp] theorem legalRunningAction_diagonal (hk : 0 < k) (w : legalPairs hk alpha) :
    legalRunningAction hk alpha w w =
      runningCost hk (legalState hk alpha w) (legalVelocity hk alpha w) :=
  fullRunningAction_diagonal hk w.val.1 w.val.2

theorem legalRunningAction_symmetric (hk : 0 < k) (alpha : ℝ) :
    actionSymmetric (legalRunningAction hk alpha) :=
  pullAction_symm _ (fullRunningAction_symmetric hk alpha) _

theorem legalRunningAction_nonnegative (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) : actionPSD (legalRunningAction hk alpha) := by
  intro w
  rw [legalRunningAction_diagonal]
  exact runningCost_nonneg hk ha ha' _ _

end RitzPk.Completion.Planar
