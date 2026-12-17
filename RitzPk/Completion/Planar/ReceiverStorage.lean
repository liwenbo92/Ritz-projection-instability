import RitzPk.Completion.Planar.CalibratedStorageForms
import RitzPk.Completion.Planar.BellmanTrajectory

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Polynomial
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ}

/-- H is anchored at both endpoints; this map uses its endpoint at one
only to form the polynomial quotient.  Its other anchor is retained in
the complete state type. -/
def stateHAnchorLinear (k : ℕ) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] lineAnchor k 1 where
  toFun x := ⟨x.2.2.2.val,x.2.2.2.property.2⟩
  map_add' x y := rfl
  map_smul' a x := rfl

def stateHFactorLinear (hk : 0 < k) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] Polynomial ℝ :=
  (lineAnchorFactorLinear hk).comp (stateHAnchorLinear k alpha)

def receiverQStorage (hk : 0 < k) (alpha : ℝ) : RealAction (PlanarState k alpha) :=
  pullAction calibrationStorageAction (stateQFactorLinear hk alpha)

def receiverHStorage (hk : 0 < k) (alpha : ℝ) : RealAction (PlanarState k alpha) :=
  pullAction calibrationStorageAction (stateHFactorLinear hk alpha)

/-- The all-characteristic-data storage floor: no endpoint correction
and no mixed forcing primitive occurs in this action. -/
def receiverStorageAction (hk : 0 < k) (alpha : ℝ) :
    RealAction (PlanarState k alpha) :=
  (5/3:ℝ) • receiverQStorage hk alpha+(1-alpha)⁻¹ • receiverHStorage hk alpha

@[simp] theorem receiverQStorage_apply (hk : 0 < k) (x y : PlanarState k alpha) :
    receiverQStorage hk alpha x y =
      RitzPk.Strip.storage (lineAnchorFactor hk x.2.1) (lineAnchorFactor hk y.2.1) := rfl

@[simp] theorem receiverHStorage_apply (hk : 0 < k) (x y : PlanarState k alpha) :
    receiverHStorage hk alpha x y = RitzPk.Strip.storage
      (lineAnchorFactor hk (stateHAnchorLinear k alpha x))
      (lineAnchorFactor hk (stateHAnchorLinear k alpha y)) := rfl

@[simp] theorem receiverStorageAction_apply (hk : 0 < k) (x y : PlanarState k alpha) :
    receiverStorageAction hk alpha x y =
      (5/3:ℝ)*receiverQStorage hk alpha x y+
        (1-alpha)⁻¹*receiverHStorage hk alpha x y := rfl

theorem receiverQStorage_symmetric (hk : 0 < k) :
    actionSymmetric (receiverQStorage hk alpha) := by
  intro x y
  exact RitzPk.Strip.storage_symm _ _

theorem receiverHStorage_symmetric (hk : 0 < k) :
    actionSymmetric (receiverHStorage hk alpha) := by
  intro x y
  exact RitzPk.Strip.storage_symm _ _

theorem receiverStorageAction_symmetric (hk : 0 < k) :
    actionSymmetric (receiverStorageAction hk alpha) := by
  intro x y
  rw [receiverStorageAction_apply,receiverStorageAction_apply,
    receiverQStorage_symmetric hk x y,receiverHStorage_symmetric hk x y]

theorem receiverQStorage_nonnegative (hk : 0 < k) (x : PlanarState k alpha) :
    0 ≤ receiverQStorage hk alpha x x := RitzPk.Strip.storage_nonneg _

theorem receiverHStorage_nonnegative (hk : 0 < k) (x : PlanarState k alpha) :
    0 ≤ receiverHStorage hk alpha x x := RitzPk.Strip.storage_nonneg _

theorem receiverStorageAction_nonnegative (hk : 0 < k) (ha : alpha < 1) :
    actionPSD (receiverStorageAction hk alpha) := by
  intro x
  rw [receiverStorageAction_apply]
  exact add_nonneg (mul_nonneg (by norm_num) (receiverQStorage_nonnegative hk x))
    (mul_nonneg (inv_nonneg.mpr (by linarith)) (receiverHStorage_nonnegative hk x))

theorem linePolynomialOf_shortVelocity_factor (hk : 0 < k)
    (x v : PlanarState k alpha) :
    linePolynomialOf (shortVelocity hk x v) = RitzPk.Strip.transportVelocity
      (lineAnchorFactor hk (stateHAnchorLinear k alpha x))
      (lineAnchorFactor hk (stateHAnchorLinear k alpha v)) := by
  unfold shortVelocity
  rw [linePolynomialOf_add,linePolynomialOf_euler]
  change linePolynomialOf (stateHAnchorLinear k alpha v).val+
      X*derivative (linePolynomialOf (stateHAnchorLinear k alpha x).val)=_
  rw [← lineAnchorFactor_identity hk (stateHAnchorLinear k alpha x),
    ← lineAnchorFactor_identity hk (stateHAnchorLinear k alpha v)]
  rfl

/-- The full long action dominates 5/3 times its complete transport
norm, including the top-degree coefficient. -/
theorem runningCost_receiver_transport_lower (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (x v : PlanarState k alpha) :
    (5/3:ℝ)*stripPair k (longF hk x v) (longF hk x v)+
      (1-alpha)⁻¹*stripPair k (shortVelocity hk x v) (shortVelocity hk x v) ≤
        runningCost hk x v := by
  have hc := planar_coefficients alpha ha ha'
  have hlong := RitzPk.Strip.longCost_lower k (planarA alpha) (planarB alpha)
    hc.1 hc.2.1 (linePolynomialOf (longF hk x v)) (linePolynomialOf (longG hk x v))
  have hcoef := hc.2.2.2.2
  unfold planarC at hcoef
  rw [hcoef,← linePolynomialOf_sub,← stripPair_eq_exactPair,
    ← stripPair_eq_exactPair,← stripPair_eq_exactPair] at hlong
  have hshort : 0 ≤ (1-alpha)*(∫ t in (0:ℝ)..1,
      lineValue (lineDerivative x.2.2.2.val) t*
        lineValue (lineDerivative x.2.2.2.val) t) :=
    mul_nonneg (by linarith) (lineL2_nonneg _)
  unfold runningCost
  linarith

/-- Pointwise storage inequality for every full state and velocity.
It even holds without the characteristic legality constraint. -/
theorem receiverStorage_residual_nonnegative (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (x v : PlanarState k alpha) :
    0 ≤ runningCost hk x v+2*receiverStorageAction hk alpha x v := by
  let pq := lineAnchorFactor hk x.2.1
  let vq := lineAnchorFactor hk v.2.1
  let pH := lineAnchorFactor hk (stateHAnchorLinear k alpha x)
  let vH := lineAnchorFactor hk (stateHAnchorLinear k alpha v)
  have hq := RitzPk.Strip.storage_identity k pq pq vq vq
    (lineAnchorFactor_degree hk x.2.1) (lineAnchorFactor_degree hk x.2.1)
  have hH := RitzPk.Strip.storage_identity k pH pH vH vH
    (lineAnchorFactor_degree hk (stateHAnchorLinear k alpha x))
    (lineAnchorFactor_degree hk (stateHAnchorLinear k alpha x))
  have hqnon := RitzPk.Strip.exactPair_nonneg k (RitzPk.Strip.correctedVelocity pq vq)
  have hHnon := RitzPk.Strip.exactPair_nonneg k (RitzPk.Strip.correctedVelocity pH vH)
  have hqrewrite : RitzPk.Strip.exactPair k (RitzPk.Strip.transportVelocity pq vq)
      (RitzPk.Strip.transportVelocity pq vq)=stripPair k (longF hk x v) (longF hk x v) := by
    rw [stripPair_eq_exactPair,linePolynomialOf_longF_factor]
  have hHrewrite : RitzPk.Strip.exactPair k (RitzPk.Strip.transportVelocity pH vH)
      (RitzPk.Strip.transportVelocity pH vH)=
        stripPair k (shortVelocity hk x v) (shortVelocity hk x v) := by
    rw [stripPair_eq_exactPair,linePolynomialOf_shortVelocity_factor]
  rw [hqrewrite,RitzPk.Strip.storageRate,RitzPk.Strip.storage_symm vq pq] at hq
  rw [hHrewrite,RitzPk.Strip.storageRate,RitzPk.Strip.storage_symm vH pH] at hH
  have hqpaid : 0 ≤ (5/3:ℝ)*(stripPair k (longF hk x v) (longF hk x v)+
      2*receiverQStorage hk alpha x v) := by
    have he : stripPair k (longF hk x v) (longF hk x v)+
        2*receiverQStorage hk alpha x v=
          RitzPk.Strip.exactPair k (RitzPk.Strip.correctedVelocity pq vq)
            (RitzPk.Strip.correctedVelocity pq vq) := by
      change _+2*RitzPk.Strip.storage pq vq=_
      linarith
    rw [he]
    exact mul_nonneg (by norm_num) hqnon
  have hHpaid : 0 ≤ (1-alpha)⁻¹*
      (stripPair k (shortVelocity hk x v) (shortVelocity hk x v)+
        2*receiverHStorage hk alpha x v) := by
    have he : stripPair k (shortVelocity hk x v) (shortVelocity hk x v)+
        2*receiverHStorage hk alpha x v=
          RitzPk.Strip.exactPair k (RitzPk.Strip.correctedVelocity pH vH)
            (RitzPk.Strip.correctedVelocity pH vH) := by
      change _+2*RitzPk.Strip.storage pH vH=_
      linarith
    rw [he]
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) hHnon
  rw [receiverStorageAction_apply]
  linarith [runningCost_receiver_transport_lower hk ha ha' x v]

namespace FullTrajectory
variable (hk : 0 < k) (T : FullTrajectory (alpha := alpha) hk)

/-- A storage lower inequality only needs the pointwise inequality and
the original decay/integrability class. It does not need a second
Bellman equation, a new minimizer or an assumed limiting floor. -/
theorem storage_lower_of_residual (S : RealAction (PlanarState k alpha))
    (hS : actionSymmetric S)
    (hres : ∀ s, 0 ≤ s → 0 ≤ runningCost hk (T.state s) (T.velocity s)+
      2*S (T.state s) (T.velocity s)) :
    S (T.state 0) (T.state 0) ≤ T.cost hk := by
  have hfinite (t : ℝ) (ht : 0 ≤ t) :
      S (T.state 0) (T.state 0)-S (T.state t) (T.state t) ≤
        ∫ s in (0:ℝ)..t, runningCost hk (T.state s) (T.velocity s) := by
    have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
      (g := fun s => -S (T.state s) (T.state s))
      (g' := fun s => -(2*S (T.state s) (T.velocity s)))
      (φ := fun s => runningCost hk (T.state s) (T.velocity s))
      (by
        intro s hs
        exact (T.storage_hasDerivAt hk S hS s hs.1).neg.continuousAt.continuousWithinAt)
      (by
        intro s hs
        exact (T.storage_hasDerivAt hk S hS s hs.1.le).neg.hasDerivWithinAt)
      (T.integrable.mono_set (fun s hs => hs.1))
      (by intro s hs; linarith [hres s hs.1.le])
    simpa only [neg_sub_neg] using h
  apply le_of_tendsto_of_tendsto
    (f := fun t => S (T.state 0) (T.state 0)-S (T.state t) (T.state t))
    (g := fun t => ∫ s in (0:ℝ)..t, runningCost hk (T.state s) (T.velocity s))
    (by simpa only [sub_zero] using tendsto_const_nhds.sub (T.storage_tendsto_zero hk S))
    (T.finite_cost_tendsto hk)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact hfinite t ht

theorem receiverStorage_le_cost (ha : 0 < alpha) (ha' : alpha < 2/3) :
    receiverStorageAction hk alpha (T.state 0) (T.state 0) ≤ T.cost hk :=
  T.storage_lower_of_residual hk (receiverStorageAction hk alpha)
    (receiverStorageAction_symmetric hk)
    (fun s _ => receiverStorage_residual_nonnegative hk ha ha' (T.state s) (T.velocity s))

end FullTrajectory

theorem FullBellmanValue.receiverStorage_le (hk : 0 < k)
    (V : FullBellmanValue (alpha := alpha) hk) (ha : 0 < alpha) (ha' : alpha < 2/3)
    (x : PlanarState k alpha) : receiverStorageAction hk alpha x x ≤ V.P x x := by
  obtain ⟨T,hT0,hTcost⟩ := V.attained_path x
  simpa only [hT0,hTcost] using T.receiverStorage_le_cost hk ha ha'

/-- On [0,1], (1-t)^2 ≤ 1-t. This elementary comparison makes the
polynomial-factor storage positive without a singular endpoint theorem. -/
theorem anchored_lineL2_le_storage (hk : 0 < k) (q : lineAnchor k 1) :
    (∫ t in (0:ℝ)..1, lineValue q.val t*lineValue q.val t) ≤
      RitzPk.Strip.storage (lineAnchorFactor hk q) (lineAnchorFactor hk q) := by
  let p := lineAnchorFactor hk q
  have he (t : ℝ) : lineValue q.val t=(1-t)*p.eval t := by
    rw [← linePolynomialOf_eval,← lineAnchorFactor_identity hk q]
    simp only [RitzPk.Strip.anchored,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_one,Polynomial.eval_X,p]
  have hcont : Continuous (fun t : ℝ => (1-t)*p.eval t*p.eval t) := by
    fun_prop
  change _ ≤ ∫ t in (0:ℝ)..1, ((1-X)*p*p).eval t
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (((lineValue_continuous q.val).mul (lineValue_continuous q.val)).intervalIntegrable 0 1)
    (hcont.intervalIntegrable 0 1)
  intro t ht
  rw [Pi.mul_apply,he]
  have h := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (p.eval t))
  nlinarith

theorem anchored_storage_zero_iff (hk : 0 < k) (q : lineAnchor k 1) :
    RitzPk.Strip.storage (lineAnchorFactor hk q) (lineAnchorFactor hk q)=0 ↔ q=0 := by
  constructor
  · intro h
    have hle := anchored_lineL2_le_storage hk q
    have hnon := lineL2_nonneg q.val
    have hq : q.val=0 := (lineL2_eq_zero_iff q.val).mp (by linarith)
    exact Subtype.ext hq
  · intro h
    subst q
    simp [lineAnchorFactor_zero,RitzPk.Strip.storage,RitzPk.Strip.moment]

theorem receiverQStorage_zero_iff (hk : 0 < k) (x : PlanarState k alpha) :
    receiverQStorage hk alpha x x=0 ↔ x.2.1=0 := anchored_storage_zero_iff hk x.2.1

theorem receiverHStorage_zero_iff (hk : 0 < k) (x : PlanarState k alpha) :
    receiverHStorage hk alpha x x=0 ↔ x.2.2.2=0 := by
  rw [receiverHStorage_apply,anchored_storage_zero_iff]
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv
  · intro h
    apply Subtype.ext
    have hv := congrArg Subtype.val h
    exact hv

end RitzPk.Completion.Planar
