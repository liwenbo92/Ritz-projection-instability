import RitzPk.Completion.Planar.UnforcedTrajectoryAdapters
import RitzPk.Completion.Planar.MixedResolvent

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

theorem anchored_injective : Function.Injective RitzPk.Strip.anchored := by
  intro p q h
  have hne : (1-X : Polynomial ℝ) ≠ 0 := by
    intro he
    have hc := congrArg (fun r : Polynomial ℝ => r.coeff 0) he
    norm_num at hc
  exact mul_left_cancel₀ hne h

/-- The factor is canonical even though its first construction used
choice.  Multiplication by the nonzero polynomial 1-X is injective. -/
def lineAnchorFactorLinear (hk : 0 < k) : lineAnchor k 1 →ₗ[ℝ] Polynomial ℝ where
  toFun := lineAnchorFactor hk
  map_add' q r := by
    apply anchored_injective
    rw [lineAnchorFactor_identity]
    change linePolynomialOf (q.val+r.val) =
      RitzPk.Strip.anchored (lineAnchorFactor hk q+lineAnchorFactor hk r)
    rw [linePolynomialOf_add,← lineAnchorFactor_identity hk q,
      ← lineAnchorFactor_identity hk r]
    exact (mul_add _ _ _).symm
  map_smul' a q := by
    apply anchored_injective
    rw [lineAnchorFactor_identity]
    change linePolynomialOf (a • q.val) =
      RitzPk.Strip.anchored (a • lineAnchorFactor hk q)
    rw [linePolynomialOf_smul,← lineAnchorFactor_identity hk q,
      Polynomial.smul_eq_C_mul]
    unfold RitzPk.Strip.anchored
    ring

@[simp] theorem lineAnchorFactor_zero (hk : 0 < k) :
    lineAnchorFactor hk (0 : lineAnchor k 1) = 0 :=
  (lineAnchorFactorLinear hk).map_zero

def stateQAnchorLinear (k : ℕ) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] lineAnchor k 1 where
  toFun x := x.2.1
  map_add' x y := rfl
  map_smul' a x := rfl

def stateQFactorLinear (hk : 0 < k) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] Polynomial ℝ :=
  (lineAnchorFactorLinear hk).comp (stateQAnchorLinear k alpha)

@[simp] theorem stateQFactorLinear_apply (hk : 0 < k) (x : PlanarState k alpha) :
    stateQFactorLinear hk alpha x = lineAnchorFactor hk x.2.1 := rfl

def qEndpointLinear (k : ℕ) (alpha : ℝ) : Module.Dual ℝ (PlanarState k alpha) :=
  (lineEval k 0).comp (stateBlockLinear k alpha 1)

@[simp] theorem qEndpointLinear_apply (x : PlanarState k alpha) :
    qEndpointLinear k alpha x = lineValue x.2.1.val 0 := rfl

theorem calibrationStorage_add_left (p q y : Polynomial ℝ) :
    RitzPk.Strip.storage (p+q) y =
      RitzPk.Strip.storage p y+RitzPk.Strip.storage q y := by
  unfold RitzPk.Strip.storage
  rw [mul_add,add_mul,RitzPk.Strip.moment_add]

theorem calibrationStorage_smul_left (a : ℝ) (p y : Polynomial ℝ) :
    RitzPk.Strip.storage (a • p) y = a*RitzPk.Strip.storage p y := by
  rw [Polynomial.smul_eq_C_mul]
  unfold RitzPk.Strip.storage
  rw [show (1-X)*(C a*p)*y = C a*((1-X)*p*y) by ring,
    RitzPk.Strip.moment_scale]

def calibrationStorageAction : RealAction (Polynomial ℝ) where
  toFun p :=
    { toFun := RitzPk.Strip.storage p
      map_add' q r := by
        rw [RitzPk.Strip.storage_symm p (q+r),calibrationStorage_add_left,
          RitzPk.Strip.storage_symm q p,RitzPk.Strip.storage_symm r p]
      map_smul' a q := by
        change RitzPk.Strip.storage p (a • q) = a*RitzPk.Strip.storage p q
        rw [RitzPk.Strip.storage_symm p (a • q),calibrationStorage_smul_left,
          RitzPk.Strip.storage_symm q p] }
  map_add' p q := by apply LinearMap.ext; intro y; exact calibrationStorage_add_left p q y
  map_smul' a p := by apply LinearMap.ext; intro y; exact calibrationStorage_smul_left a p y

/-- The two linear functionals may differ: no symmetry is imposed. -/
def dualProductAction (L M : Module.Dual ℝ (PlanarState k alpha)) :
    RealAction (PlanarState k alpha) where
  toFun x := (L x) • M
  map_add' x y := by rw [map_add, add_smul]
  map_smul' a x := by
    change L (a • x) • M = a • (L x • M)
    rw [map_smul, smul_eq_mul, mul_smul]

@[simp] theorem dualProductAction_apply
    (L M : Module.Dual ℝ (PlanarState k alpha)) (x y : PlanarState k alpha) :
    dualProductAction L M x y = L x*M y := rfl

def calibrationEndpointCoefficient (k : ℕ) (alpha : ℝ) : ℝ :=
  (planarB alpha*endpointRate alpha-(5/3:ℝ))/endpointDimension k

/-- Complete-state storage for the unforced/full-comparison pairing.
The factor storage and scalar endpoint storage are symmetric; the
forcing primitive q_x(0) I(F_y) is not symmetrized. -/
def calibratedStorageAction (hk : 0 < k) (alpha : ℝ) (ha' : alpha < 2/3) :
    RealAction (PlanarState k alpha) :=
  (5/3:ℝ) • pullAction calibrationStorageAction (stateQFactorLinear hk alpha) +
    calibrationEndpointCoefficient k alpha •
      pullAction scalarProductAction (qEndpointLinear k alpha) +
    dualProductAction (qEndpointLinear k alpha) (mixedStateLinear alpha ha')

theorem calibratedStorageAction_apply (hk : 0 < k) (ha' : alpha < 2/3)
    (x y : PlanarState k alpha) :
    calibratedStorageAction hk alpha ha' x y =
      (5/3:ℝ)*RitzPk.Strip.storage (lineAnchorFactor hk x.2.1) (lineAnchorFactor hk y.2.1)+
      calibrationEndpointCoefficient k alpha*(lineValue x.2.1.val 0*lineValue y.2.1.val 0)+
      lineValue x.2.1.val 0*mixedFunctional alpha y.1.val := rfl

theorem linePolynomialOf_longF_factor (hk : 0 < k) (x v : PlanarState k alpha) :
    linePolynomialOf (longF hk x v) =
      RitzPk.Strip.transportVelocity (lineAnchorFactor hk x.2.1)
        (lineAnchorFactor hk v.2.1) := by
  unfold longF
  rw [linePolynomialOf_add,linePolynomialOf_euler,
    ← lineAnchorFactor_identity hk x.2.1,← lineAnchorFactor_identity hk v.2.1]
  rfl

/-- The complete c-velocity is anchored at zero.  Therefore only the
actual F forcing contributes to the endpoint of the comparison control. -/
theorem linePolynomialOf_longG_endpoint (hk : 0 < k) (x v : PlanarState k alpha) :
    (linePolynomialOf (longG hk x v)).eval 0 =
      alpha*lineValue (lineDerivative x.1.val) 0 := by
  rw [linePolynomialOf_eval]
  change lineValue v.2.2.1.val 0+0*lineValue (lineDerivative x.2.2.1.val) 0+
    alpha*lineValue (lineDerivative x.1.val) 0 = _
  rw [show lineValue v.2.2.1.val 0 = 0 from v.2.2.1.property]
  ring

theorem calibratedStorageAction_unforced_forced (hk : 0 < k) (ha' : alpha < 2/3)
    (q : lineAnchor k 1) (c : lineAnchor k 0) (F : lineAnchor k alpha) :
    calibratedStorageAction hk alpha ha' (0,q,c,0) (F,0,0,0) =
      lineValue q.val 0*mixedFunctional alpha F.val := by
  rw [calibratedStorageAction_apply]
  simp [lineAnchorFactor_zero,RitzPk.Strip.storage,RitzPk.Strip.moment,lineValue]

end RitzPk.Completion.Planar
