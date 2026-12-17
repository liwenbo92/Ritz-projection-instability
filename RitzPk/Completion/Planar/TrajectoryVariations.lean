import RitzPk.Completion.Planar.BellmanTrajectory
import RitzPk.Completion.Planar.OneFibrePolarization

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ}

theorem coefficientSq_smul (a : ℝ) (q : totalDegreeSpace 1 k) :
    coefficientSq (a • q) = a^2*coefficientSq q := by
  simp only [coefficientSq,map_smul,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem coefficientSq_add_le (q r : totalDegreeSpace 1 k) :
    coefficientSq (q+r) ≤ 2*(coefficientSq q+coefficientSq r) := by
  have h (i : Exponent 1 k) :
      ((polynomialEvalEquiv 1 k).symm q i+(polynomialEvalEquiv 1 k).symm r i)^2 ≤
      2*(((polynomialEvalEquiv 1 k).symm q i)^2+
        ((polynomialEvalEquiv 1 k).symm r i)^2) := by
    nlinarith [sq_nonneg ((polynomialEvalEquiv 1 k).symm q i-
      (polynomialEvalEquiv 1 k).symm r i)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa only [coefficientSq,map_add,Pi.add_apply,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    using hs

theorem stateSq_smul (a : ℝ) (x : PlanarState k alpha) :
    stateSq (a • x) = a^2*stateSq x := by
  change coefficientSq (a • x.1.val)+coefficientSq (a • x.2.1.val)+
    coefficientSq (a • x.2.2.1.val)+coefficientSq (a • x.2.2.2.val) = _
  simp only [coefficientSq_smul,stateSq]
  ring

theorem stateSq_add_le (x y : PlanarState k alpha) :
    stateSq (x+y) ≤ 2*(stateSq x+stateSq y) := by
  have hF := coefficientSq_add_le x.1.val y.1.val
  have hq := coefficientSq_add_le x.2.1.val y.2.1.val
  have hc := coefficientSq_add_le x.2.2.1.val y.2.2.1.val
  have hH := coefficientSq_add_le x.2.2.2.val y.2.2.2.val
  change coefficientSq (x.1.val+y.1.val)+coefficientSq (x.2.1.val+y.2.1.val)+
    coefficientSq (x.2.2.1.val+y.2.2.1.val)+
      coefficientSq (x.2.2.2.val+y.2.2.2.val) ≤ _
  unfold stateSq
  linarith

theorem stateCoefficient_variation (x y : PlanarState k alpha) (t : ℝ)
    (block : Fin 4) (a : Exponent 1 k) :
    stateCoefficient (x+t • y) block a =
      stateCoefficient x block a+t*stateCoefficient y block a := by
  have h := congrFun ((stateCoefficientMap k alpha).map_add x (t • y)) (block,a)
  simpa only [map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using! h

theorem legalVelocity_variation (hk : 0 < k) (x v y w : PlanarState k alpha)
    (hx : LegalVelocity hk x v) (hy : LegalVelocity hk y w) (t : ℝ) :
    LegalVelocity hk (x+t • y) (v+t • w) := by
  apply (mem_legalPairs hk _ _).mp
  change (x,v)+t • (y,w) ∈ legalPairs hk alpha
  exact (legalPairs hk alpha).add_mem ((mem_legalPairs hk _ _).mpr hx)
    ((legalPairs hk alpha).smul_mem t ((mem_legalPairs hk _ _).mpr hy))

/-- A mixed pullback of a bilinear action; the two embeddings may differ.
It is used only to reduce scalar continuity to the complete state
coefficient representation already proved in BellmanTrajectory. -/
def pairStateAction (A : RealAction (FullPair k alpha))
    (L M : PlanarState k alpha →ₗ[ℝ] FullPair k alpha) :
    RealAction (PlanarState k alpha) where
  toFun x := (A (L x)).comp M
  map_add' x y := by apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' a x := by
    apply LinearMap.ext; intro z
    simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]

def statePairLeft (k : ℕ) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] FullPair k alpha :=
  (LinearMap.id : Module.End ℝ (PlanarState k alpha)).prod 0

def statePairRight (k : ℕ) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] FullPair k alpha :=
  (0 : Module.End ℝ (PlanarState k alpha)).prod LinearMap.id

theorem fullPairAction_split (A : RealAction (FullPair k alpha))
    (x v y w : PlanarState k alpha) :
    A (x,v) (y,w) =
      pairStateAction A (statePairLeft k alpha) (statePairLeft k alpha) x y+
      pairStateAction A (statePairLeft k alpha) (statePairRight k alpha) x w+
      pairStateAction A (statePairRight k alpha) (statePairLeft k alpha) v y+
      pairStateAction A (statePairRight k alpha) (statePairRight k alpha) v w := by
  have hsplit (a b : PlanarState k alpha) :
      (a,b) = statePairLeft k alpha a+statePairRight k alpha b := by
    change (a,b) = (a,0)+(0,b)
    simp
  conv_lhs => rw [hsplit x v,hsplit y w]
  simp only [map_add,LinearMap.add_apply]
  rw [← add_assoc,add_right_comm _ (A (statePairRight k alpha v) (statePairLeft k alpha y))]
  rfl

theorem fullPairAction_continuousOn (A : RealAction (FullPair k alpha))
    (x v y w : ℝ → PlanarState k alpha) (S : Set ℝ)
    (hx : ∀ block a, ContinuousOn (fun s => stateCoefficient (x s) block a) S)
    (hv : ∀ block a, ContinuousOn (fun s => stateCoefficient (v s) block a) S)
    (hy : ∀ block a, ContinuousOn (fun s => stateCoefficient (y s) block a) S)
    (hw : ∀ block a, ContinuousOn (fun s => stateCoefficient (w s) block a) S) :
    ContinuousOn (fun s => A (x s,v s) (y s,w s)) S := by
  have he : (fun s => A (x s,v s) (y s,w s)) = fun s =>
      pairStateAction A (statePairLeft k alpha) (statePairLeft k alpha) (x s) (y s)+
      pairStateAction A (statePairLeft k alpha) (statePairRight k alpha) (x s) (w s)+
      pairStateAction A (statePairRight k alpha) (statePairLeft k alpha) (v s) (y s)+
      pairStateAction A (statePairRight k alpha) (statePairRight k alpha) (v s) (w s) := by
    funext s
    exact fullPairAction_split A _ _ _ _
  rw [he]
  exact (((stateAction_continuousOn _ _ _ S hx hy).add
    (stateAction_continuousOn _ _ _ S hx hw)).add
    (stateAction_continuousOn _ _ _ S hv hy)).add
    (stateAction_continuousOn _ _ _ S hv hw)

/-- A loose but sufficient polarization bound, obtained directly from
the two nonnegative squares.  It does not require invertibility. -/
theorem action_abs_le_diagonal_sum {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A : RealAction X) (hA : actionSymmetric A) (hpos : actionPSD A) (x y : X) :
    |A x y| ≤ A x x+A y y := by
  have hp := hpos (x+(1:ℝ) • y)
  have hm := hpos (x+(-1:ℝ) • y)
  rw [action_expand A hA] at hp hm
  have hx := hpos x
  have hy := hpos y
  apply abs_le.mpr
  constructor <;> norm_num at hp hm <;> linarith

theorem runningCost_variation (hk : 0 < k) (x v y w : PlanarState k alpha) (t : ℝ) :
    runningCost hk (x+t • y) (v+t • w) = runningCost hk x v+
      2*t*fullRunningAction hk alpha (x,v) (y,w)+t^2*runningCost hk y w := by
  rw [← fullRunningAction_diagonal hk (x+t • y) (v+t • w)]
  simpa only [fullRunningAction_diagonal hk x v,fullRunningAction_diagonal hk y w] using!
    action_expand (fullRunningAction hk alpha) (fullRunningAction_symmetric hk alpha)
      (x,v) (y,w) t

namespace FullTrajectory
variable (hk : 0 < k) (U Y : FullTrajectory (alpha := alpha) hk)

def integralPairing : ℝ :=
  ∫ s in Ici (0:ℝ), fullRunningAction hk alpha (U.state s,U.velocity s)
    (Y.state s,Y.velocity s)

@[simp] theorem integralPairing_self : U.integralPairing hk U = U.cost hk := by
  simp only [integralPairing,cost,fullRunningAction_diagonal]

theorem integralPairing_symmetric : U.integralPairing hk Y = Y.integralPairing hk U := by
  unfold integralPairing
  congr 1
  funext s
  exact fullRunningAction_symmetric hk alpha _ _

/-- Cross integrability follows from positivity of the actual full cost
and the original trajectories' integrability; it is not an extra field. -/
theorem pairing_integrable (ha : 0 < alpha) (ha' : alpha < 2/3) :
    IntegrableOn (fun s => fullRunningAction hk alpha
      (U.state s,U.velocity s) (Y.state s,Y.velocity s)) (Ici (0:ℝ)) := by
  have hcont := fullPairAction_continuousOn (fullRunningAction hk alpha)
    U.state U.velocity Y.state Y.velocity (Ici (0:ℝ))
    (U.state_continuous hk) U.velocity_continuous
    (Y.state_continuous hk) Y.velocity_continuous
  apply (U.integrable.add Y.integrable).mono' (hcont.aestronglyMeasurable measurableSet_Ici)
  exact Filter.Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs]
    simpa only [fullRunningAction_diagonal] using!
      action_abs_le_diagonal_sum (fullRunningAction hk alpha)
        (fullRunningAction_symmetric hk alpha)
        (by
          rintro ⟨x,v⟩
          rw [fullRunningAction_diagonal]
          exact runningCost_nonneg hk ha ha' x v)
        (U.state s,U.velocity s) (Y.state s,Y.velocity s))

theorem variation_exponential (t : ℝ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ s, 0 ≤ s →
      stateSq (U.state s+t • Y.state s)+stateSq (U.velocity s+t • Y.velocity s) ≤
        C^2*Real.exp (-2*c*s) := by
  obtain ⟨CU,cU,hCU,hcU,hU⟩ := U.exponential
  obtain ⟨CY,cY,hCY,hcY,hY⟩ := Y.exponential
  let D := 2*CU^2+2*t^2*CY^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨Real.sqrt D+1,min cU cY,by positivity,lt_min hcU hcY,?_⟩
  intro s hs
  have heU : Real.exp (-2*cU*s) ≤ Real.exp (-2*min cU cY*s) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_left cU cY]
  have heY : Real.exp (-2*cY*s) ≤ Real.exp (-2*min cU cY*s) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_right cU cY]
  have hsum : stateSq (U.state s+t • Y.state s)+
      stateSq (U.velocity s+t • Y.velocity s) ≤
        2*(stateSq (U.state s)+stateSq (U.velocity s))+
          2*t^2*(stateSq (Y.state s)+stateSq (Y.velocity s)) := by
    have hx := stateSq_add_le (U.state s) (t • Y.state s)
    have hv := stateSq_add_le (U.velocity s) (t • Y.velocity s)
    rw [stateSq_smul] at hx hv
    nlinarith
  calc
    _ ≤ 2*(stateSq (U.state s)+stateSq (U.velocity s))+
          2*t^2*(stateSq (Y.state s)+stateSq (Y.velocity s)) := hsum
    _ ≤ 2*(CU^2*Real.exp (-2*cU*s))+2*t^2*(CY^2*Real.exp (-2*cY*s)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hU s hs) (by norm_num))
        (mul_le_mul_of_nonneg_left (hY s hs) (by positivity))
    _ ≤ 2*(CU^2*Real.exp (-2*min cU cY*s))+
          2*t^2*(CY^2*Real.exp (-2*min cU cY*s)) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left heU (sq_nonneg CU)) (by norm_num))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left heY (sq_nonneg CY)) (by positivity))
    _ = D*Real.exp (-2*min cU cY*s) := by dsimp [D]; ring
    _ ≤ (Real.sqrt D+1)^2*Real.exp (-2*min cU cY*s) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [Real.sq_sqrt hD,Real.sqrt_nonneg D]

/-- The full legal class is closed under U+tY.  Physical positivity is
used only for the integrable cross-cost bound, not to restrict controls. -/
def variation (ha : 0 < alpha) (ha' : alpha < 2/3) (t : ℝ) :
    FullTrajectory (alpha := alpha) hk where
  state s := U.state s+t • Y.state s
  velocity s := U.velocity s+t • Y.velocity s
  legal s hs := legalVelocity_variation hk _ _ _ _ (U.legal s hs) (Y.legal s hs) t
  derivative s hs block a := by
    simpa only [stateCoefficient_variation] using!
      (U.derivative s hs block a).add ((Y.derivative s hs block a).const_mul t)
  velocity_continuous block a := by
    simpa only [stateCoefficient_variation] using!
      (U.velocity_continuous block a).add
        (continuousOn_const.mul (Y.velocity_continuous block a))
  exponential := U.variation_exponential hk Y t
  integrable := by
    have h := (U.integrable.add ((U.pairing_integrable hk Y ha ha').const_mul (2*t))).add
      (Y.integrable.const_mul (t^2))
    simpa only [runningCost_variation] using! h

@[simp] theorem variation_initial (ha : 0 < alpha) (ha' : alpha < 2/3) (t : ℝ) :
    (U.variation hk Y ha ha' t).state 0 = U.state 0+t • Y.state 0 := rfl

theorem variation_cost (ha : 0 < alpha) (ha' : alpha < 2/3) (t : ℝ) :
    (U.variation hk Y ha ha' t).cost hk =
      U.cost hk+2*t*U.integralPairing hk Y+t^2*Y.cost hk := by
  change (∫ s in Ici (0:ℝ), runningCost hk
    (U.state s+t • Y.state s) (U.velocity s+t • Y.velocity s)) = _
  simp_rw [runningCost_variation]
  rw [integral_add
    (Integrable.fun_add U.integrable ((U.pairing_integrable hk Y ha ha').const_mul (2*t)))
    (Y.integrable.const_mul (t^2))]
  rw [integral_add U.integrable ((U.pairing_integrable hk Y ha ha').const_mul (2*t)),
    integral_const_mul,integral_const_mul]
  rfl

theorem cost_nonnegative (ha : 0 < alpha) (ha' : alpha < 2/3) : 0 ≤ U.cost hk :=
  integral_nonneg (fun s => runningCost_nonneg hk ha ha' _ _)

end FullTrajectory

namespace FullBellmanValue
variable (hk : 0 < k) (ha : 0 < alpha) (ha' : alpha < 2/3)
  (V : FullBellmanValue (alpha := alpha) hk)

include ha ha' in
/-- One attained fibre pairs correctly with every legal comparison.
The variations and their quadratic integral formula are now constructed,
rather than supplied as premises by the caller. -/
theorem pairing_of_attained_trajectory (U Y : FullTrajectory (alpha := alpha) hk)
    (hU : U.cost hk=V.P (U.state 0) (U.state 0)) :
    V.P (U.state 0) (Y.state 0)=U.integralPairing hk Y := by
  exact V.pairing_of_legal_variations hk U Y hU (U.integralPairing hk Y)
    (fun t => U.variation hk Y ha ha' t)
    (fun t => U.variation_initial hk Y ha ha' t)
    (fun t => U.variation_cost hk Y ha ha' t)

include ha ha' in
/-- A calibrated integral row depending only on the comparison's
initial state proves attainment.  A single attained comparison in the
same fibre is enough; arbitrary comparisons are not asserted optimal. -/
theorem attains_of_initial_pairing (U : FullTrajectory (alpha := alpha) hk)
    (L : Module.Dual ℝ (PlanarState k alpha))
    (hrow : ∀ Y : FullTrajectory (alpha := alpha) hk,
      U.integralPairing hk Y=L (Y.state 0)) :
    U.cost hk=V.P (U.state 0) (U.state 0) := by
  obtain ⟨Y,hY0,hY⟩ := V.attained_path (U.state 0)
  have hself : U.cost hk=L (U.state 0) := by
    simpa only [FullTrajectory.integralPairing_self] using hrow U
  have hpair : U.integralPairing hk Y=U.cost hk := by
    rw [hrow Y,hY0,← hself]
  have hdiff := (U.variation hk Y ha ha' (-1)).cost_nonnegative hk ha ha'
  rw [U.variation_cost hk Y ha ha' (-1),hpair,hY] at hdiff
  have hlower := V.lower_bound U
  norm_num at hdiff
  linarith

include ha ha' in
/-- The exact bilinear row follows from a calibration against the full
trajectory class and its explicit initial-state functional. -/
theorem row_of_initial_pairing (U : FullTrajectory (alpha := alpha) hk)
    (L : Module.Dual ℝ (PlanarState k alpha))
    (hrow : ∀ Y : FullTrajectory (alpha := alpha) hk,
      U.integralPairing hk Y=L (Y.state 0))
    (x : PlanarState k alpha) : V.P (U.state 0) x=L x := by
  obtain ⟨Y,hY0,hY⟩ := V.attained_path x
  have h := V.pairing_of_attained_trajectory hk ha ha' U Y
    (V.attains_of_initial_pairing hk ha ha' U L hrow)
  rw [hY0,hrow Y,hY0] at h
  exact h

end FullBellmanValue
end RitzPk.Completion.Planar
