import RitzPk.Completion.Planar.SourceVariationLimits
import RitzPk.Completion.Planar.Bellman

/-!
# Quantitative complete source-row error on one actual physical family

The exact source first variation has error epsilon times a complete
cap/minimizing-velocity row. Actual full minimizing-control convergence
and complete cap-matrix convergence make that finite row uniformly
bounded, including its finite prefix. No assumed row norm or response
estimate is introduced.

An early scalar epsilon < sqrt(u) budget is retained through both genuine
physical subsequences. The resulting row estimate has the original
O(sqrt(u))*sqrt(stateSq) form on every full state and every index. This is
an estimate for the actual variational row. Identification with the
source-cut term of the physical aggregate still requires its separate
finite-width trace identity; receiver energy/edges are not produced here.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ} {hk : 0 < k}

/-- Uniformity on the complete state follows from finitely many actual
coefficient generators. The generators include every F,q,c,H coordinate;
no independent basis, positive-dimensional bubble block or reduced trace
space is assumed. -/
theorem stateLinear_uniform_bound_of_generator_limits
    (A : ℕ → Module.Dual ℝ (PlanarState k alpha))
    (hA : ∀ i : StateCoefficientIndex k,
      ∃ b : ℝ, Tendsto (fun j => A j (stateCoefficientGenerator k alpha i))
        atTop (𝓝 b)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j x, |A j x| ≤ B*Real.sqrt (stateSq x) := by
  choose b hb using hA
  have hbound (i : StateCoefficientIndex k) := realSequence_abs_bound_of_tendsto
    (fun j => A j (stateCoefficientGenerator k alpha i)) (b i) (hb i)
  choose C hC hAC using hbound
  let B : ℝ := 1+∑ i : StateCoefficientIndex k, C i
  have hsum : 0 ≤ ∑ i : StateCoefficientIndex k, C i :=
    Finset.sum_nonneg (fun i _ => (hC i).le)
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro j x
  rw [stateLinear_expand (A j) x]
  calc
    _ ≤ ∑ i : StateCoefficientIndex k,
        |stateCoefficient x i.1 i.2*A j (stateCoefficientGenerator k alpha i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : StateCoefficientIndex k, Real.sqrt (stateSq x)*C i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (stateCoefficient_abs_le x i) (hAC i j)
        (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (stateSq x)*(∑ i : StateCoefficientIndex k, C i) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt (stateSq x)*B := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      dsimp [B]
      linarith
    _ = B*Real.sqrt (stateSq x) := mul_comm _ _

namespace PhysicalLimit
variable (L : PhysicalLimit (alpha := alpha) hk)

/-- The complete cap row evaluated on the actual optimizing velocity.
Linearity comes from the original finite full minimization, not from an
independently chosen response or an asserted row bound. -/
def sourceVelocityCapRow (C : EndpointCalibration k) (j : ℕ) :
    Module.Dual ℝ (PlanarState k alpha) :=
  (((L.sequence.model j).normalizedCap hk).flip (sourceState C alpha)).comp
    ((L.sequence.model j).normalizedMinimizerVelocityLinear hk)

@[simp] theorem sourceVelocityCapRow_apply (C : EndpointCalibration k)
    (j : ℕ) (x : PlanarState k alpha) :
    L.sourceVelocityCapRow C j x=(L.sequence.model j).normalizedCap hk
      ((L.sequence.model j).normalizedCentralVelocity hk x
        ((L.sequence.model j).normalizedMinimizer hk x)) (sourceState C alpha) := rfl

/-- Each coefficient of the actual cap/velocity row converges on the
original sequence. No additional subsequence is taken for this row. -/
theorem sourceVelocityCapRow_converges (C : EndpointCalibration k)
    (x : PlanarState k alpha) :
    ∃ b : ℝ, Tendsto (fun j => L.sourceVelocityCapRow C j x) atTop (𝓝 b) := by
  obtain ⟨v,hlegal,hv,hattained⟩ := L.minimizing_controls x
  refine ⟨L.value.P v (sourceState C alpha),?_⟩
  have h := stateAction_converging_right
    (fun j => (L.sequence.model j).normalizedCap hk) L.value.P L.cap_converges
    (sourceState C alpha)
    (fun j => (L.sequence.model j).normalizedCentralVelocity hk x
      ((L.sequence.model j).normalizedMinimizer hk x)) v hv
  have hswap : (fun j => L.sourceVelocityCapRow C j x)=
      (fun j => (L.sequence.model j).normalizedCap hk (sourceState C alpha)
        ((L.sequence.model j).normalizedCentralVelocity hk x
          ((L.sequence.model j).normalizedMinimizer hk x))) := by
    funext j
    rw [L.sourceVelocityCapRow_apply C j x]
    exact (L.sequence.model j).normalizedCap_symmetric hk _ _
  rw [hswap,L.value.symmetric v (sourceState C alpha)]
  exact h

/-- The genuine cap and minimizing-control limits imply one all-index
bound on the whole row, rather than separate constants depending on x. -/
theorem sourceVelocityCapRow_uniform_bound (C : EndpointCalibration k) :
    ∃ B : ℝ, 0 < B ∧ ∀ j x,
      |L.sourceVelocityCapRow C j x| ≤ B*Real.sqrt (stateSq x) :=
  stateLinear_uniform_bound_of_generator_limits (L.sourceVelocityCapRow C)
    (fun i => L.sourceVelocityCapRow_converges C (stateCoefficientGenerator k alpha i))

/-- The exact original sqrt(u) rate for the variational source row.
The only extra scalar bound was paid by selecting epsilon before either
compactness subsequence; the row constant itself is derived from the
actual full-state limits, and includes all initial indices. -/
theorem sourceVariationalRow_sqrt_bound (strip : FullStripLift k)
    (he : ∀ j, (L.sequence.parameters j).epsilon ≤ 1/4)
    (hsg : ∀ j, RitzPk.PlanarGeometry.FullSigns alpha (L.sequence.parameters j).u
      (L.sequence.parameters j).eta (L.sequence.parameters j).zeta
      (L.sequence.parameters j).epsilon)
    (C : EndpointCalibration k)
    (hwidth : ∀ j, (L.sequence.parameters j).epsilon ≤
      Real.sqrt (L.sequence.parameters j).u) :
    ∃ B : ℝ, 0 < B ∧ ∀ j x,
      |L.sourceVariationalRow strip he hsg C j x+
        (1-alpha)*(L.sequence.model j).normalizedCap hk x (sourceState C alpha)| ≤
      B*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x) := by
  obtain ⟨B,hB,hbound⟩ := L.sourceVelocityCapRow_uniform_bound C
  have ha : 0 < 1-alpha := by linarith [(L.sequence.model 0).positive.alpha_lt]
  refine ⟨(1-alpha)*B,mul_pos ha hB,?_⟩
  intro j x
  have heq : L.sourceVariationalRow strip he hsg C j x+
      (1-alpha)*(L.sequence.model j).normalizedCap hk x (sourceState C alpha)=
      -(1-alpha)*(L.sequence.parameters j).epsilon*L.sourceVelocityCapRow C j x := by
    exact L.sourceVariationalError_apply strip he hsg C j x
  rw [heq,abs_mul,abs_mul,abs_neg,abs_of_pos ha,
    abs_of_pos (L.sequence.model j).positive.epsilon_pos]
  calc
    _ ≤ ((1-alpha)*(L.sequence.parameters j).epsilon)*(B*Real.sqrt (stateSq x)) :=
      mul_le_mul_of_nonneg_left (hbound j x)
        (mul_nonneg ha.le (L.sequence.model j).positive.epsilon_pos.le)
    _ ≤ ((1-alpha)*Real.sqrt (L.sequence.parameters j).u)*(B*Real.sqrt (stateSq x)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwidth j) ha.le)
        (mul_nonneg hB.le (Real.sqrt_nonneg _))
    _ = _ := by ring

end PhysicalLimit

/-- Construct, rather than assume, a physical Bellman limit satisfying
all signs, the final-width quarter bound and the exact complete source
row rate. Original cap/recovery/control budgets are retained by the
stronger ordered producer. No receiver or transfer identity is asserted. -/
theorem physicalLimit_quantitative_source_exists (k : ℕ) (hk : 0 < k) (alpha : ℝ)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) (C : EndpointCalibration k) :
    ∃ L : PhysicalLimit (alpha := alpha) hk,
    ∃ W : OrderedPhysicalWitness sourceRowPhysicalTolerances L.sequence,
    ∃ B : ℝ, 0 < B ∧ ∀ j x,
      |L.sourceVariationalRow strip W.epsilon_quarter W.fullSigns C j x+
        (1-alpha)*(L.sequence.model j).normalizedCap hk x (sourceState C alpha)| ≤
      B*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x) := by
  obtain ⟨L,⟨W⟩⟩ := physicalLimit_exists_ordered k hk alpha ha ha' hgeometry
    sourceRowPhysicalTolerances
  obtain ⟨B,hB,hbound⟩ := L.sourceVariationalRow_sqrt_bound strip
    W.epsilon_quarter W.fullSigns C (fun j => (W.epsilon_lt_sqrt_u j).le)
  exact ⟨L,W,B,hB,hbound⟩

end RitzPk.Completion.Planar
