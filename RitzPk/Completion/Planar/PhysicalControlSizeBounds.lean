import RitzPk.Completion.Planar.SourceVariationBounds
import RitzPk.Completion.Planar.VelocityMinimizerTracking

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- Finitely many actual coefficient limits control the whole
endomorphism on every original state and every index. -/
theorem stateOperator_uniform_sq_bound_of_limits
    (T : ℕ → Module.End ℝ (PlanarState k alpha))
    (hT : ∀ x : PlanarState k alpha, ∃ v : PlanarState k alpha,
      StateConverges (fun j => T j x) v) :
    ∃ B : ℝ, 0 < B ∧ ∀ j x, stateSq (T j x) ≤ B*stateSq x := by
  let row (i : StateCoefficientIndex k) (j : ℕ) : Module.Dual ℝ (PlanarState k alpha) :=
    ((LinearMap.proj i).comp (stateCoefficientMap k alpha)).comp (T j)
  have hrow (i : StateCoefficientIndex k) := stateLinear_uniform_bound_of_generator_limits
    (row i) (by
      intro a
      obtain ⟨v,hv⟩ := hT (stateCoefficientGenerator k alpha a)
      exact ⟨stateCoefficient v i.1 i.2,hv i.1 i.2⟩)
  choose C hC hbound using hrow
  let B : ℝ := 1+∑ i : StateCoefficientIndex k, (C i)^2
  have hsum0 : 0 ≤ ∑ i : StateCoefficientIndex k, (C i)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro j x
  rw [stateSq_eq_coefficient_sum]
  calc
    _ ≤ ∑ i : StateCoefficientIndex k, (C i)^2*stateSq x := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (sq_le_sq₀ (abs_nonneg (row i j x))
        (mul_nonneg (hC i).le (Real.sqrt_nonneg (stateSq x)))).mpr (hbound i j x)
      simpa only [row,LinearMap.comp_apply,LinearMap.proj_apply,
        sq_abs,mul_pow,Real.sq_sqrt (stateSq_nonneg x)] using h
    _ = (∑ i : StateCoefficientIndex k, (C i)^2)*stateSq x :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ B*stateSq x := by
      apply mul_le_mul_of_nonneg_right _ (stateSq_nonneg x)
      dsimp [B]
      linarith

/-- A complete matrix with convergent finite entries has one uniform
bilinear bound. No symmetry, positive definiteness, independent ambient
generators or uniform spectral inverse is needed. -/
theorem stateAction_uniform_bound_of_generator_limits
    (A : ℕ → RealAction (PlanarState k alpha))
    (hA : ∀ i l : StateCoefficientIndex k, ∃ b : ℝ,
      Tendsto (fun j => A j (stateCoefficientGenerator k alpha i)
        (stateCoefficientGenerator k alpha l)) atTop (𝓝 b)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j x y,
      |A j x y| ≤ B*Real.sqrt (stateSq x)*Real.sqrt (stateSq y) := by
  have hrow (l : StateCoefficientIndex k) := stateLinear_uniform_bound_of_generator_limits
    (fun j => (A j).flip (stateCoefficientGenerator k alpha l)) (fun i => hA i l)
  choose C hC hbound using hrow
  let B : ℝ := 1+∑ i : StateCoefficientIndex k, C i
  have hsum0 : 0 ≤ ∑ i : StateCoefficientIndex k, C i :=
    Finset.sum_nonneg (fun i _ => (hC i).le)
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro j x y
  rw [stateLinear_expand (A j x) y]
  calc
    _ ≤ ∑ i : StateCoefficientIndex k,
        |stateCoefficient y i.1 i.2*A j x (stateCoefficientGenerator k alpha i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : StateCoefficientIndex k,
        C i*Real.sqrt (stateSq x)*Real.sqrt (stateSq y) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      have h := mul_le_mul (stateCoefficient_abs_le y i) (hbound i j x)
        (abs_nonneg _) (Real.sqrt_nonneg _)
      rw [mul_comm (Real.sqrt (stateSq y))] at h
      exact h
    _ = (∑ i : StateCoefficientIndex k, C i)*Real.sqrt (stateSq x)*Real.sqrt (stateSq y) := by
      rw [Finset.sum_mul,Finset.sum_mul]
    _ ≤ B*Real.sqrt (stateSq x)*Real.sqrt (stateSq y) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      dsimp [B]
      linarith

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- The actual cap with its second input equal to the actual complete
minimizing velocity. This is bilinear on independent root arguments. -/
def normalizedMinimizerMixedCap : RealAction (PlanarState k alpha) where
  toFun x := (R.normalizedCap hk x).comp (R.normalizedMinimizerVelocityLinear hk)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    rw [map_add (R.normalizedCap hk) x y]
    rfl
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    rw [map_smul (R.normalizedCap hk) c x,RingHom.id_apply]
    rfl

@[simp] theorem normalizedMinimizerMixedCap_apply (x y : PlanarState k alpha) :
    R.normalizedMinimizerMixedCap hk x y=R.normalizedCap hk x
      (R.normalizedCentralVelocity hk y (R.normalizedMinimizer hk y)) := rfl

end PhysicalModel

namespace PhysicalLimit
variable {hk : 0 < k} (L : PhysicalLimit (alpha := alpha) hk)

theorem normalizedMinimizerVelocity_uniform_sq_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ j x,
      stateSq ((L.sequence.model j).normalizedCentralVelocity hk x
        ((L.sequence.model j).normalizedMinimizer hk x)) ≤ B*stateSq x := by
  apply stateOperator_uniform_sq_bound_of_limits
    (fun j => (L.sequence.model j).normalizedMinimizerVelocityLinear hk)
  intro x
  obtain ⟨v,hlegal,hv,hattained⟩ := L.minimizing_controls x
  exact ⟨v,hv⟩

/-- The inherited all-index characteristic tolerance already bounds
its complete coefficient square by the original full state square. -/
theorem normalizedMinimizer_characteristic_sq_le (j : ℕ) (x : PlanarState k alpha) :
    coefficientSq ((L.sequence.model j).characteristicMismatch hk
      ((L.sequence.model j).normalizedMinimizer hk x)) ≤ stateSq x := by
  have hr : 0 ≤ L.receiverConstant*(L.sequence.parameters j).eta/(L.sequence.parameters j).u :=
    div_nonneg (mul_nonneg L.receiverConstant_pos.le (L.sequence.model j).positive.eta_pos.le)
      (L.sequence.model j).positive.u_pos.le
  have hunit : 1/(j+1 : ℝ) ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ)<j+1)).mpr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hpay := (L.characteristic_tolerance j).trans hunit
  have hsq := (sq_le_sq₀
    (mul_nonneg (L.characteristicConstant_pos j).le (Real.sqrt_nonneg _)) zero_le_one).mpr hpay
  rw [mul_pow,Real.sq_sqrt hr,one_pow] at hsq
  have h := (L.characteristic_bound j x).trans
    (mul_le_mul_of_nonneg_right hsq (stateSq_nonneg x))
  simpa only [one_mul] using h

/-- The raw common scalar is retained and bounded through its actual
characteristic anchor, rather than removed as a quotient gauge. -/
theorem normalizedRawCommonVelocity_uniform_sq_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j x,
      ((L.sequence.model j).normalizedRawCommonVelocity hk
        ((L.sequence.model j).normalizedMinimizer hk x))^2 ≤ B*stateSq x := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  have hpos : actionPositive (trialLineCoefficientAction k) := by
    intro f hf
    simpa only [trialLineCoefficientAction_diagonal] using coefficientSq_positive f hf
  have hsym : actionSymmetric (trialLineCoefficientAction k) := by
    intro f g
    simp only [trialLineCoefficientAction,LinearMap.sum_apply,pullAction_apply]
    apply Finset.sum_congr rfl
    intro a ha
    exact mul_comm _ _
  obtain ⟨B,hB,hbound⟩ := action_domination_exists (trialLineCoefficientAction k)
    (pullAction scalarProductAction (lineEval k alpha)) hsym hpos
  refine ⟨B,hB,?_⟩
  intro j x
  let m := (L.sequence.model j).characteristicMismatch hk
    ((L.sequence.model j).normalizedMinimizer hk x)
  have h := hbound m
  rw [trialLineCoefficientAction_diagonal] at h
  change lineValue m alpha*lineValue m alpha ≤ B*coefficientSq m at h
  rw [(L.sequence.model j).normalizedRawCommonVelocity_eq_characteristic_anchor hk x _
    ((L.sequence.model j).normalizedMinimizer_root hk x)]
  calc
    _ ≤ B*coefficientSq m := by simpa only [pow_two] using h
    _ ≤ B*stateSq x := mul_le_mul_of_nonneg_left
      (L.normalizedMinimizer_characteristic_sq_le j x) (le_trans zero_le_one hB)

/-- The actual full loaded cancellation controls the normalized bare
energy by a mixed cap/velocity entry. Its complete matrix converges and
therefore bounds all states on the same sequence, including the prefix. -/
theorem normalizedMinimizerEnergy_uniform_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ j x,
      (L.sequence.model j).normalizedMinimizerEnergy hk x ≤ B*stateSq x := by
  have hentry (i l : StateCoefficientIndex k) : ∃ b : ℝ,
      Tendsto (fun j => (L.sequence.model j).normalizedMinimizerMixedCap hk
        (stateCoefficientGenerator k alpha i) (stateCoefficientGenerator k alpha l))
        atTop (𝓝 b) := by
    obtain ⟨v,hlegal,hv,hattained⟩ := L.minimizing_controls (stateCoefficientGenerator k alpha l)
    refine ⟨L.value.P (stateCoefficientGenerator k alpha i) v,?_⟩
    exact stateAction_converging_right
      (fun j => (L.sequence.model j).normalizedCap hk) L.value.P L.cap_converges
      (stateCoefficientGenerator k alpha i)
      (fun j => (L.sequence.model j).normalizedMinimizerVelocityLinear hk
        (stateCoefficientGenerator k alpha l)) v hv
  obtain ⟨B,hB,hbound⟩ := stateAction_uniform_bound_of_generator_limits
    (fun j => (L.sequence.model j).normalizedMinimizerMixedCap hk) hentry
  refine ⟨2*B,mul_pos (by norm_num) hB,?_⟩
  intro j x
  have habs := hbound j x x
  rw [mul_assoc,Real.mul_self_sqrt (stateSq_nonneg x)] at habs
  have henergy := (L.sequence.model j).normalizedMinimizerEnergy_le_mixed hk x
  have hsign := neg_le_abs ((L.sequence.model j).normalizedMinimizerMixedCap hk x x)
  change (L.sequence.model j).normalizedMinimizerEnergy hk x ≤
    -2*(L.sequence.model j).normalizedMinimizerMixedCap hk x x at henergy
  linarith only [henergy,hsign,habs]

/-- All four state blocks, the full optimizing velocity, the actual
raw common scalar and the complete normalized bare energy have one
all-state, all-index bound derived from the original PhysicalLimit. -/
theorem normalizedCurrentControlSize_uniform_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j x,
      (L.sequence.model j).normalizedCurrentControlSize hk x ≤ B*stateSq x := by
  obtain ⟨V,hV,hvelocity⟩ := L.normalizedMinimizerVelocity_uniform_sq_bound
  obtain ⟨C,hC,hcommon⟩ := L.normalizedRawCommonVelocity_uniform_sq_bound
  obtain ⟨E,hE,henergy⟩ := L.normalizedMinimizerEnergy_uniform_bound
  refine ⟨1+V+C+E,by linarith,?_⟩
  intro j x
  have hv := hvelocity j x
  have hc := hcommon j x
  have he := henergy j x
  change stateSq x+stateSq ((L.sequence.model j).normalizedCentralVelocity hk x
      ((L.sequence.model j).normalizedMinimizer hk x))+
    ((L.sequence.model j).normalizedRawCommonVelocity hk
      ((L.sequence.model j).normalizedMinimizer hk x))^2+
    (L.sequence.model j).normalizedMinimizerEnergy hk x ≤ (1+V+C+E)*stateSq x
  linarith only [hv,hc,he]

end PhysicalLimit
end RitzPk.Completion.Planar
