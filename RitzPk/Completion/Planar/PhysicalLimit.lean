import RitzPk.Completion.Planar.BellmanBase

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology

variable {k : ℕ} {alpha : ℝ}

structure PhysicalLimit (hk : 0 < k) where
  sequence : PhysicalSequence alpha
  value : FullBellmanValue (alpha := alpha) hk
  cap_converges : ∀ x y, Tendsto
    (fun j => (sequence.model j).normalizedCap hk x y) atTop (𝓝 (value.P x y))
  minimizing_controls : ∀ x, ∃ v : PlanarState k alpha,
    LegalVelocity hk x v ∧
    StateConverges (fun j => (sequence.model j).normalizedCentralVelocity hk x
      ((sequence.model j).normalizedMinimizer hk x)) v ∧
    runningCost hk x v+2*value.P x v = 0
  characteristicConstant : ℕ → ℝ
  characteristicConstant_pos : ∀ j, 0 < characteristicConstant j
  receiverConstant : ℝ
  receiverConstant_pos : 0 < receiverConstant
  characteristic_bound : ∀ j x, coefficientSq
    ((sequence.model j).characteristicMismatch hk
      ((sequence.model j).normalizedMinimizer hk x)) ≤
    (characteristicConstant j)^2*
      (receiverConstant*(sequence.parameters j).eta/(sequence.parameters j).u)*stateSq x
  characteristic_tolerance : ∀ j, characteristicConstant j*Real.sqrt
    (receiverConstant*(sequence.parameters j).eta/(sequence.parameters j).u) ≤ 1/(j+1 : ℝ)
  contact_bias_paid_early : ∀ j t, t ∈ Icc (0:ℝ) 1 →
    |((sequence.parameters j).eta/3)*(11/4-2*((sequence.parameters j).u+
      (1-(sequence.parameters j).u)*t))| ≤ 1/(j+1 : ℝ)
  full_mismatch_zero : ∀ x a, Tendsto
    (fun j => (polynomialEvalEquiv 1 k).symm
      ((sequence.model j).characteristicMismatch hk
        ((sequence.model j).normalizedMinimizer hk x)) a) atTop (𝓝 0)
  lower : ∀ x (U : ∀ j, (sequence.model j).geometry.Gauge
      (sequence.model j).traceGeometry k) v L,
    (∀ j, ((sequence.model j).response k hk).root (U j) =
      (sequence.model j).normalizedRoot hk x) →
    StateConverges (fun j => (sequence.model j).normalizedCentralVelocity hk x (U j)) v →
    Tendsto (fun j => (sequence.model j).finiteResidual hk x (U j)) atTop (𝓝 L) →
    LegalVelocity hk x v → runningCost hk x v+2*value.P x v ≤ L
  recovery : ∀ x v, LegalVelocity hk x v →
    ∃ U : ∀ j, (sequence.model j).geometry.Gauge (sequence.model j).traceGeometry k,
    (∀ j, ((sequence.model j).response k hk).root (U j) =
      (sequence.model j).normalizedRoot hk x) ∧
    StateConverges (fun j => (sequence.model j).normalizedCentralVelocity hk x (U j)) v ∧
    Tendsto (fun j => (sequence.model j).finiteResidual hk x (U j)) atTop
      (𝓝 (runningCost hk x v+2*value.P x v))

/-- A convergent real sequence has one bound on its whole actual range,
including all indices before the convergence threshold. -/
theorem realSequence_abs_bound_of_tendsto (f : ℕ → ℝ) (b : ℝ)
    (hf : Tendsto f atTop (𝓝 b)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j, |f j| ≤ B := by
  have hevent : ∀ᶠ j in atTop, |f j| < |b|+1 :=
    hf.abs.eventually (gt_mem_nhds (by linarith : |b| < |b|+1))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hevent
  let B : ℝ := |b|+1+∑ j ∈ Finset.range N, |f j|
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, |f j| :=
    Finset.sum_nonneg (fun j _ => abs_nonneg (f j))
  refine ⟨B,by dsimp [B]; linarith [abs_nonneg b],?_⟩
  intro j
  by_cases hj : N ≤ j
  · have h := hN j hj
    dsimp [B]
    linarith
  · have h := Finset.single_le_sum (fun i _ => abs_nonneg (f i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hj))
    dsimp [B]
    linarith [abs_nonneg b]

end RitzPk.Completion.Planar
