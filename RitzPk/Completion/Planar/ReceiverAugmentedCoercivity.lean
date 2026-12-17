import RitzPk.Completion.Planar.ReceiverStorage
import RitzPk.Completion.Planar.PhysicalLimit
import RitzPk.Completion.Planar.VelocityUniformControl

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ}

def receiverContactPolynomial (k : ℕ) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  stateBlockLinear k alpha 2+
    (lineConstantLinear k).comp ((lineEval k 0).comp (stateBlockLinear k alpha 0))-
      stateBlockLinear k alpha 1

@[simp] theorem receiverContactPolynomial_apply (x : PlanarState k alpha) :
    receiverContactPolynomial k alpha x=
      x.2.2.1.val+lineConstant k (lineValue x.1.val 0)-x.2.1.val := rfl

def receiverObservationAction (k : ℕ) (alpha : ℝ) :
    RealAction (PlanarState k alpha) :=
  pullAction (X := PlanarState k alpha) (trialLineCoefficientAction k) (stateBlockLinear k alpha 0)+
    pullAction (X := PlanarState k alpha) (trialLineCoefficientAction k) (receiverContactPolynomial k alpha)

def receiverObservationSq (x : PlanarState k alpha) : ℝ :=
  coefficientSq x.1.val+coefficientSq (receiverContactPolynomial k alpha x)

@[simp] theorem receiverObservationAction_diagonal (x : PlanarState k alpha) :
    receiverObservationAction k alpha x x=receiverObservationSq x := by
  change trialLineCoefficientAction k x.1.val x.1.val+
    trialLineCoefficientAction k (receiverContactPolynomial k alpha x)
      (receiverContactPolynomial k alpha x)=_
  simp only [trialLineCoefficientAction_diagonal,receiverObservationSq]

theorem receiverObservationAction_symmetric :
    actionSymmetric (receiverObservationAction k alpha) := by
  intro x y
  have hsym : actionSymmetric (trialLineCoefficientAction k) := by
    intro f g
    simp only [trialLineCoefficientAction,LinearMap.sum_apply,pullAction_apply]
    apply Finset.sum_congr rfl
    intro a ha
    exact mul_comm _ _
  simp only [receiverObservationAction,LinearMap.add_apply,pullAction_apply]
  exact congrArg₂ (· + ·) (hsym _ _) (hsym _ _)

theorem receiverObservationSq_nonnegative (x : PlanarState k alpha) :
    0 ≤ receiverObservationSq x :=
  add_nonneg (coefficientSq_nonneg _) (coefficientSq_nonneg _)

/-- Complete detection uses the entire q,H storage and the entire two
observations; no endpoint-only surrogate is substituted. -/
theorem receiverStorage_observation_positive (hk : 0 < k) (ha : alpha < 1) :
    actionPositive (receiverStorageAction hk alpha+receiverObservationAction k alpha) := by
  intro x hx
  change 0 < receiverStorageAction hk alpha x x+receiverObservationAction k alpha x x
  rw [receiverStorageAction_apply,receiverObservationAction_diagonal]
  have hq := receiverQStorage_nonnegative hk x
  have hH := receiverHStorage_nonnegative hk x
  have hF := coefficientSq_nonneg x.1.val
  have hC := coefficientSq_nonneg (receiverContactPolynomial k alpha x)
  have hd : 0 < (1-alpha)⁻¹ := inv_pos.mpr (by linarith)
  have hnon : 0 ≤ (5/3:ℝ)*receiverQStorage hk alpha x x+
      (1-alpha)⁻¹*receiverHStorage hk alpha x x+receiverObservationSq x := by
    unfold receiverObservationSq
    positivity
  apply lt_of_le_of_ne hnon
  intro hz
  have hzero : (5/3:ℝ)*receiverQStorage hk alpha x x+
      (1-alpha)⁻¹*receiverHStorage hk alpha x x+
      (coefficientSq x.1.val+coefficientSq (receiverContactPolynomial k alpha x))=0 :=
    hz.symm
  have hscale : (0:ℝ) < 5/3 := by norm_num
  have nq := mul_nonneg hscale.le hq
  have nH := mul_nonneg hd.le hH
  obtain ⟨est,eobs⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg nq nH) (add_nonneg hF hC)).mp hzero
  obtain ⟨eqs,eHs⟩ := (add_eq_zero_iff_of_nonneg nq nH).mp est
  obtain ⟨hF0,hC0⟩ := (add_eq_zero_iff_of_nonneg hF hC).mp eobs
  have hq0 := (mul_eq_zero.mp eqs).resolve_left hscale.ne'
  have hH0 := (mul_eq_zero.mp eHs).resolve_left hd.ne'
  have eq := (receiverQStorage_zero_iff hk x).mp hq0
  have eH := (receiverHStorage_zero_iff hk x).mp hH0
  have eF : x.1=0 := Subtype.ext ((coefficientSq_eq_zero_iff _).mp hF0)
  have eC := (coefficientSq_eq_zero_iff _).mp hC0
  have ec : x.2.2.1=0 := by
    apply Subtype.ext
    have hconst : lineConstant k 0=0 := (lineConstantLinear k).map_zero
    rw [receiverContactPolynomial_apply,eF,eq] at eC
    change x.2.2.1.val+lineConstant k (lineValue (0 : totalDegreeSpace 1 k) 0)-0=0 at eC
    rw [lineValue_zero,hconst,add_zero,sub_zero] at eC
    exact eC
  exact hx (Prod.ext eF (Prod.ext eq (Prod.ext ec eH)))

def FullBellmanValue.augmentedReceiverAction {hk : 0 < k}
    (V : FullBellmanValue (alpha := alpha) hk) : RealAction (PlanarState k alpha) :=
  V.P+receiverObservationAction k alpha

theorem FullBellmanValue.augmentedReceiverAction_symmetric {hk : 0 < k}
    (V : FullBellmanValue (alpha := alpha) hk) :
    actionSymmetric V.augmentedReceiverAction := by
  intro x y
  change V.P x y+receiverObservationAction k alpha x y=
    V.P y x+receiverObservationAction k alpha y x
  rw [V.symmetric x y,receiverObservationAction_symmetric x y]

theorem FullBellmanValue.augmentedReceiverAction_positive (hk : 0 < k)
    (V : FullBellmanValue (alpha := alpha) hk) (ha : 0 < alpha) (ha' : alpha < 2/3) :
    actionPositive V.augmentedReceiverAction := by
  intro x hx
  have hpos := receiverStorage_observation_positive hk (by linarith) x hx
  have hfloor := V.receiverStorage_le hk ha ha' x
  change 0 < V.P x x+receiverObservationAction k alpha x x
  change 0 < receiverStorageAction hk alpha x x+receiverObservationAction k alpha x x at hpos
  exact lt_of_lt_of_le hpos (add_le_add hfloor le_rfl)

theorem FullBellmanValue.receiver_coercivity (hk : 0 < k)
    (V : FullBellmanValue (alpha := alpha) hk) (ha : 0 < alpha) (ha' : alpha < 2/3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : PlanarState k alpha,
      stateSq x ≤ C*(V.P x x+receiverObservationSq x) := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := PlanarState k alpha)
    V.augmentedReceiverAction (trialStateCoefficientAction k alpha)
    V.augmentedReceiverAction_symmetric (V.augmentedReceiverAction_positive hk ha ha')
  refine ⟨C,hC,?_⟩
  intro x
  simpa only [trialStateCoefficientAction_diagonal,FullBellmanValue.augmentedReceiverAction,
    LinearMap.add_apply,receiverObservationAction_diagonal] using hbound x

namespace PhysicalLimit
variable {hk : 0 < k} (L : PhysicalLimit (alpha := alpha) hk)

/-- One tail and one constant before every receiver state. This is a
finite-matrix consequence of actual cap convergence, after positivity
has been proved for the augmented full limiting action. -/
theorem receiver_eventual_coercivity (ha : 0 < alpha) (ha' : alpha < 2/3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ j in atTop, ∀ x : PlanarState k alpha,
      stateSq x ≤ C*((L.sequence.model j).normalizedCap hk x x+receiverObservationSq x) := by
  let A : ℕ → RealAction (PlanarState k alpha) := fun j =>
    (L.sequence.model j).normalizedCap hk+receiverObservationAction k alpha
  have hconv (x y : PlanarState k alpha) :
      Tendsto (fun j => A j x y) atTop (𝓝 (L.value.augmentedReceiverAction x y)) := by
    exact (L.cap_converges x y).add_const (receiverObservationAction k alpha x y)
  obtain ⟨C,hC,hbound⟩ := positiveAction_eventual_domination (X := PlanarState k alpha) A
    L.value.augmentedReceiverAction (trialStateCoefficientAction k alpha)
    L.value.augmentedReceiverAction_symmetric
    (L.value.augmentedReceiverAction_positive hk ha ha') hconv
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with j hj
  intro x
  simpa only [trialStateCoefficientAction_diagonal,A,LinearMap.add_apply,
    receiverObservationAction_diagonal] using hj x

/-- Energy and observations give a bound on the actual full moving
state without selecting a receiver subsequence. The finite prefix is
paid by an explicit finite sum, so the resulting bound holds at every
index and keeps the already chosen physical sequence. -/
theorem receiver_full_state_bound (ha : 0 < alpha) (ha' : alpha < 2/3)
    (z : ℕ → PlanarState k alpha) (E O : ℝ)
    (henergy : ∀ j, (L.sequence.model j).normalizedCap hk (z j) (z j) ≤ E)
    (hobservation : ∀ j, receiverObservationSq (z j) ≤ O) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, stateSq (z j) ≤ C := by
  obtain ⟨A,hA,hcoercive⟩ := L.receiver_eventual_coercivity ha ha'
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hcoercive
  let C : ℝ := 1+|A*(E+O)|+∑ j ∈ Finset.range N, stateSq (z j)
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, stateSq (z j) :=
    Finset.sum_nonneg (fun j _ => stateSq_nonneg (z j))
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro j
  by_cases hj : N ≤ j
  · have h := (hN j hj (z j)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (henergy j) (hobservation j))
        (le_trans zero_le_one hA))
    have habs := le_abs_self (A*(E+O))
    dsimp [C]
    linarith
  · have hjN : j ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hj)
    have h := Finset.single_le_sum (fun i _ => stateSq_nonneg (z i)) hjN
    dsimp [C]
    linarith [abs_nonneg (A*(E+O))]

end PhysicalLimit
end RitzPk.Completion.Planar
