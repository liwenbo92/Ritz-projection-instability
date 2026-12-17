import RitzPk.Completion.Planar.PhysicalCapTrial

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

def trialCoefficientLinear (k : ℕ) (a : Exponent 1 k) :
    totalDegreeSpace 1 k →ₗ[ℝ] ℝ where
  toFun q := (polynomialEvalEquiv 1 k).symm q a
  map_add' q r := by simp only [map_add,Pi.add_apply]
  map_smul' c q := by simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

def trialLineCoefficientAction (k : ℕ) : RealAction (totalDegreeSpace 1 k) :=
  ∑ a : Exponent 1 k, pullAction scalarProductAction (trialCoefficientLinear k a)

@[simp] theorem trialLineCoefficientAction_diagonal (q : totalDegreeSpace 1 k) :
    trialLineCoefficientAction k q q = coefficientSq q := by
  simp only [trialLineCoefficientAction,LinearMap.sum_apply,pullAction_apply,
    scalarProductAction,trialCoefficientLinear,coefficientSq,pow_two]
  rfl

def trialStateCoefficientAction (k : ℕ) (alpha : ℝ) : RealAction (PlanarState k alpha) :=
  pullAction (trialLineCoefficientAction k) (stateBlockLinear k alpha 0)+
    pullAction (trialLineCoefficientAction k) (stateBlockLinear k alpha 1)+
    pullAction (trialLineCoefficientAction k) (stateBlockLinear k alpha 2)+
    pullAction (trialLineCoefficientAction k) (stateBlockLinear k alpha 3)

@[simp] theorem trialStateCoefficientAction_diagonal (x : PlanarState k alpha) :
    trialStateCoefficientAction k alpha x x = stateSq x := by
  change trialLineCoefficientAction k x.1.val x.1.val+
    trialLineCoefficientAction k x.2.1.val x.2.1.val+
    trialLineCoefficientAction k x.2.2.1.val x.2.2.1.val+
    trialLineCoefficientAction k x.2.2.2.val x.2.2.2.val = _
  simp only [trialLineCoefficientAction_diagonal,stateSq]

theorem physicalTrialStorage_controls_stateSq :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : PlanarState k alpha,
      stateSq x ≤ C*physicalTrialStorage k alpha x x := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := PlanarState k alpha)
    (physicalTrialStorage k alpha) (trialStateCoefficientAction k alpha)
    physicalTrialStorage_symmetric physicalTrialStorage_positive
  exact ⟨C,hC,fun x => by simpa only [trialStateCoefficientAction_diagonal] using hbound x⟩

/-- This positive margin is obtained before any physical response or cap
subsequence is selected. It sees every original state coefficient. -/
theorem physicalTrialStorage_coercive :
    ∃ margin : ℝ, 0 < margin ∧ ∀ x : PlanarState k alpha,
      margin*stateSq x ≤ physicalTrialStorage k alpha x x := by
  obtain ⟨C,hC,hbound⟩ := physicalTrialStorage_controls_stateSq (k := k) (alpha := alpha)
  have hC0 : 0 < C := by linarith
  refine ⟨1/C,one_div_pos.mpr hC0,?_⟩
  intro x
  rw [one_div,mul_comm,← div_eq_mul_inv]
  exact (div_le_iff₀ hC0).mpr (by simpa only [mul_comm] using hbound x)

private theorem constant_affine_combination {X : Type*} [AddCommGroup X] [Module ℝ X]
    (x : X) (t : ℝ) : x = x + t • (x - x) := by
  rw [sub_self, smul_zero, add_zero]

private theorem add_smul_zero_state {X : Type*} [AddCommGroup X] [Module ℝ X]
    (x : X) (t : ℝ) : x = x + t • (0 : X) := by
  rw [smul_zero, add_zero]

private def difference_generator {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A B : Module.End ℝ X) : Module.End ℝ X := A - B

/-- Exact affine dependence on eta, with the anchored common velocity
retained in both endpoint generators. -/
theorem physicalTrialGenerator_affine (hk : 0 < k) (eta : ℝ)
    (x : PlanarState k alpha) :
    physicalTrialGenerator hk alpha eta x = physicalTrialGenerator hk alpha 0 x+
      eta • (physicalTrialGenerator hk alpha 1 x-physicalTrialGenerator hk alpha 0 x) := by
  apply Prod.ext
  · apply Subtype.ext
    apply lineValue_injective
    funext t
    change -(t*lineValue (lineDerivative x.1.val) t-
        physicalTrialCenter alpha eta*lineValue (lineDerivative x.1.val) t)-
      (physicalTrialCenter alpha eta-alpha)*lineValue (lineDerivative x.1.val) alpha =
      (-(t*lineValue (lineDerivative x.1.val) t-
          physicalTrialCenter alpha 0*lineValue (lineDerivative x.1.val) t)-
        (physicalTrialCenter alpha 0-alpha)*lineValue (lineDerivative x.1.val) alpha)+
      eta*((-(t*lineValue (lineDerivative x.1.val) t-
          physicalTrialCenter alpha 1*lineValue (lineDerivative x.1.val) t)-
        (physicalTrialCenter alpha 1-alpha)*lineValue (lineDerivative x.1.val) alpha)-
        (-(t*lineValue (lineDerivative x.1.val) t-
          physicalTrialCenter alpha 0*lineValue (lineDerivative x.1.val) t)-
        (physicalTrialCenter alpha 0-alpha)*lineValue (lineDerivative x.1.val) alpha))
    unfold physicalTrialCenter
    ring
  · apply Prod.ext
    · change -x.2.1 = -x.2.1+eta • (-x.2.1-(-x.2.1))
      exact constant_affine_combination (-x.2.1) eta
    · apply Prod.ext
      · change -x.2.2.1 = -x.2.2.1+eta • (-x.2.2.1-(-x.2.2.1))
        exact constant_affine_combination (-x.2.2.1) eta
      · change -x.2.2.2 = -x.2.2.2+eta • (-x.2.2.2-(-x.2.2.2))
        exact constant_affine_combination (-x.2.2.2) eta

def physicalTrialPairBase (hk : 0 < k) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] FullPair k alpha :=
  (LinearMap.id : Module.End ℝ (PlanarState k alpha)).prod (physicalTrialGenerator hk alpha 0)

def physicalTrialPairChange (hk : 0 < k) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] FullPair k alpha :=
  (0 : Module.End ℝ (PlanarState k alpha)).prod
    (difference_generator (X := PlanarState k alpha)
      (physicalTrialGenerator hk alpha 1) (physicalTrialGenerator hk alpha 0))

theorem physicalTrialPair_affine (hk : 0 < k) (eta : ℝ) (x : PlanarState k alpha) :
    (x,physicalTrialGenerator hk alpha eta x) =
      physicalTrialPairBase hk alpha x+eta • physicalTrialPairChange hk alpha x := by
  apply Prod.ext
  · change x=x+eta • 0
    exact add_smul_zero_state x eta
  · exact physicalTrialGenerator_affine hk eta x

theorem trial_action_two_term_bound {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A : RealAction X) (hAs : actionSymmetric A) (hA : actionPSD A)
    (x y : X) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    A (x+t • y) (x+t • y) ≤ 2*A x x+2*A y y := by
  have hm := hA (x+(-t) • y)
  rw [action_expand A hAs] at hm
  have hy := hA y
  have ht2 : t^2 ≤ 1 := by nlinarith
  have hty := mul_le_mul_of_nonneg_right ht2 hy
  rw [action_expand A hAs]
  nlinarith

def physicalTrialLimitingCostBound (hk : 0 < k) (alpha : ℝ) : RealAction (PlanarState k alpha) :=
  (2:ℝ) • pullAction (fullRunningAction hk alpha) (physicalTrialPairBase hk alpha)+
    (2:ℝ) • pullAction (fullRunningAction hk alpha) (physicalTrialPairChange hk alpha)

/-- A finite bound for the existing limiting running action, uniformly
along this full prelimit trial. This theorem deliberately makes no claim
about physical strip-to-frame recovery or finite epsilon remainders. -/
theorem physicalTrial_limiting_runningCost_bound (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ eta, 0 ≤ eta → eta ≤ 1 → ∀ x : PlanarState k alpha,
      runningCost hk x (physicalTrialGenerator hk alpha eta x) ≤
        C*physicalTrialStorage k alpha x x := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := PlanarState k alpha) (physicalTrialStorage k alpha)
    (physicalTrialLimitingCostBound hk alpha) physicalTrialStorage_symmetric
    physicalTrialStorage_positive
  refine ⟨C,hC,?_⟩
  intro eta heta heta' x
  have hp : actionPSD (fullRunningAction hk alpha) := by
    rintro ⟨y,v⟩
    rw [fullRunningAction_diagonal]
    exact runningCost_nonneg hk ha ha' y v
  have hb := trial_action_two_term_bound (X := FullPair k alpha) (fullRunningAction hk alpha)
    (fullRunningAction_symmetric hk alpha) hp
    (physicalTrialPairBase hk alpha x) (physicalTrialPairChange hk alpha x) eta heta heta'
  rw [← physicalTrialPair_affine,fullRunningAction_diagonal] at hb
  exact hb.trans (hbound x)

end RitzPk.Completion.Planar
