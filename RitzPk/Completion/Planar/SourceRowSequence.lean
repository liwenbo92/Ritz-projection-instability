import RitzPk.Completion.Planar.SourceCutTrialComparison
import RitzPk.Completion.Planar.CurrentControlMixedError
import RitzPk.Completion.Planar.SourceLeadingError
import RitzPk.Completion.Planar.PhysicalControlSizeBounds

/-!
# The original physical cut row on one ordered physical family

Two geometry-only final-width windows compare the actual finite cut
with its leading mismatch and the actual complete bare pairing with
its leading full-input action. The exact source calibration leaves
only a uniform sqrt(u) error. Both windows are selected at tolerance u,
before the model, cap or optimizing controls are known.

The complete control-size bound is then derived on the original
PhysicalLimit. Together with the exact stationary first variation it
gives the original all-state sqrt(u) estimate for finiteReceiverCutRow.
Only epsilon is further restricted; all previous budgets, actual source
indices, signs, fields and complete coefficient limits are retained.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

/-- Both widths are fixed from the preceding geometry alone. In
particular this definition does not use any limiting control bound. -/
def sourceCutRadius (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta zeta : ℝ) : ℝ :=
  if hu : 0 < u then min
    (sourceCut_currentControl_main_final_threshold (alpha := alpha)
      hk strip u eta zeta u hu).choose
    (normalizedCurrentControl_mixed_final_threshold (alpha := alpha)
      hk strip u eta zeta u hu).choose
  else 1

theorem sourceCutRadius_pos (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta zeta : ℝ) : 0 < sourceCutRadius hk strip alpha u eta zeta := by
  unfold sourceCutRadius
  split_ifs with hu
  · exact lt_min
      (sourceCut_currentControl_main_final_threshold (alpha := alpha)
        hk strip u eta zeta u hu).choose_spec.1
      (normalizedCurrentControl_mixed_final_threshold (alpha := alpha)
        hk strip u eta zeta u hu).choose_spec.1
  · exact zero_lt_one

namespace PhysicalModel
variable {p : Parameters} (R : PhysicalModel alpha p) (hk : 0 < k)

/-- The original variational row is the normalized actual bare pairing
with the whole source trial, including its raw common component. -/
theorem fullSourceVariationalRow_eq_normalizedBare (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (C : EndpointCalibration k) (x : PlanarState k alpha) :
    R.fullSourceVariationalRow hk strip he hsg C x=
      (1-alpha)*R.normalizedBareAction hk (R.normalizedMinimizer hk x)
        (R.normalizedVelocityTrial hk strip he hsg
          (sourceLeadingInput C alpha).1 (sourceLeadingInput C alpha).2.1
          (sourceLeadingInput C alpha).2.2) := by
  change ((1-alpha)*p.u/p.epsilon)*(R.response k hk).bare
      (R.normalizedMinimizer hk x) (R.fullSourceVariation hk strip he hsg C)=
    (1-alpha)*((p.u/p.epsilon)*(R.response k hk).bare
      (R.normalizedMinimizer hk x) (R.fullSourceVariation hk strip he hsg C))
  ring

end PhysicalModel

/-- The constant precedes all physical parameters and models. The
actual complete control size remains explicit until the family is built. -/
theorem sourceCut_variational_uniform_error (hk : 0 < k)
    (strip : FullStripLift k) (alpha : ℝ) (C : EndpointCalibration k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (p : Parameters) (R : PhysicalModel alpha p)
      (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (he : p.epsilon ≤ 1/4),
      p.epsilon < sourceCutRadius hk strip alpha p.u p.eta p.zeta →
      ∀ x : PlanarState k alpha,
        |R.finiteReceiverCutRow hk x-R.fullSourceVariationalRow hk strip he hsg C x| ≤
          A*Real.sqrt p.u*Real.sqrt (R.normalizedCurrentControlSize hk x) := by
  obtain ⟨B,hB,hleading⟩ := sourceLeadingMainCut_pairing_uniform_error hk alpha
  let a : ℝ := |1-alpha| *Real.sqrt (velocityInputSq (sourceLeadingInput C alpha))
  have ha0 : 0 ≤ a := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  refine ⟨1+B+a,by linarith,?_⟩
  intro p R hsg he hwidth x
  unfold sourceCutRadius at hwidth
  rw [dif_pos R.positive.u_pos] at hwidth
  have hcut := (sourceCut_currentControl_main_final_threshold (alpha := alpha)
    hk strip p.u p.eta p.zeta p.u R.positive.u_pos).choose_spec.2.2
      p R hsg rfl rfl rfl (hwidth.trans_le (min_le_left _ _)) he x
  have hmixed := (normalizedCurrentControl_mixed_final_threshold (alpha := alpha)
    hk strip p.u p.eta p.zeta p.u R.positive.u_pos).choose_spec.2.2
      p R hsg rfl rfl rfl (hwidth.trans_le (min_le_right _ _)) he x
        (sourceLeadingInput C alpha)
  let w := R.normalizedCurrentControlInput hk x
  let z := sourceLeadingInput C alpha
  let Q := R.normalizedCurrentControlSize hk x
  let V := R.fullSourceVariationalRow hk strip he hsg C x
  let M := sourceLeadingMainCut hk p w
  let F := (1-alpha)*normalizedVelocityLeadingAction hk p w z
  have hcut' : |R.finiteReceiverCutRow hk x-M| ≤ p.u*Real.sqrt Q := hcut
  have hlead : |M-F| ≤ B*Real.sqrt p.u*Real.sqrt Q := by
    exact (hleading p R.positive C w).trans
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (R.normalizedCurrentControlInput_sq_le hk x))
        (mul_nonneg hB0 (Real.sqrt_nonneg _)))
  have hvariation : |F-V| ≤ a*p.u*Real.sqrt Q := by
    have hid : F-V=(1-alpha)*
        (normalizedVelocityLeadingAction hk p w z-
          R.normalizedBareAction hk (R.normalizedMinimizer hk x)
            (R.normalizedVelocityTrial hk strip he hsg z.1 z.2.1 z.2.2)) := by
      dsimp only [F,V]
      rw [R.fullSourceVariationalRow_eq_normalizedBare hk strip he hsg C x]
      ring
    rw [hid,abs_mul,abs_sub_comm (normalizedVelocityLeadingAction hk p w z)
      (R.normalizedBareAction hk (R.normalizedMinimizer hk x)
        (R.normalizedVelocityTrial hk strip he hsg z.1 z.2.1 z.2.2))]
    have hh := mul_le_mul_of_nonneg_left hmixed (abs_nonneg (1-alpha))
    exact hh.trans_eq (by dsimp [a,Q,w,z]; ring)
  have husqrt : p.u ≤ Real.sqrt p.u := by
    apply (sq_le_sq₀ R.positive.u_pos.le (Real.sqrt_nonneg p.u)).mp
    rw [Real.sq_sqrt R.positive.u_pos.le]
    rw [sq]
    exact mul_le_of_le_one_right R.positive.u_pos.le (by linarith only [R.positive.u_lt])
  have hcut'' : |R.finiteReceiverCutRow hk x-M| ≤ Real.sqrt p.u*Real.sqrt Q :=
    hcut'.trans (mul_le_mul_of_nonneg_right husqrt (Real.sqrt_nonneg _))
  have hvariation' : |F-V| ≤ a*Real.sqrt p.u*Real.sqrt Q :=
    hvariation.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left husqrt ha0) (Real.sqrt_nonneg _))
  calc
    |R.finiteReceiverCutRow hk x-V| ≤ |R.finiteReceiverCutRow hk x-M|+|M-V| :=
      abs_sub_le _ _ _
    _ ≤ |R.finiteReceiverCutRow hk x-M|+(|M-F|+|F-V|) :=
      add_le_add le_rfl (abs_sub_le M F V)
    _ ≤ Real.sqrt p.u*Real.sqrt Q+
        (B*Real.sqrt p.u*Real.sqrt Q+a*Real.sqrt p.u*Real.sqrt Q) :=
      add_le_add hcut'' (add_le_add hlead hvariation')
    _ = (1+B+a)*Real.sqrt p.u*Real.sqrt Q := by ring

/-- Strengthen only the last tolerance, preserving possibly nonmonotone
source-index windows in every preexisting budget. -/
def sourceCutTolerances (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (T : OrderedPhysicalTolerances) : OrderedPhysicalTolerances where
  uTol := T.uTol
  uTol_pos := T.uTol_pos
  etaTol := T.etaTol
  etaTol_pos := T.etaTol_pos
  zetaTol := T.zetaTol
  zetaTol_pos := T.zetaTol_pos
  epsilonTol := fun j u eta zeta => min (T.epsilonTol j u eta zeta)
    (sourceCutRadius hk strip alpha u eta zeta)
  epsilonTol_pos := fun j u eta zeta hu heta hzeta =>
    lt_min (T.epsilonTol_pos j u eta zeta hu heta hzeta)
      (sourceCutRadius_pos hk strip alpha u eta zeta)

def OrderedPhysicalWitness.forgetSourceCut (hk : 0 < k) (strip : FullStripLift k)
    {T : OrderedPhysicalTolerances} {Q : PhysicalSequence alpha}
    (W : OrderedPhysicalWitness (sourceCutTolerances hk strip alpha T) Q) :
    OrderedPhysicalWitness T Q where
  sourceIndex := W.sourceIndex
  sourceIndex_strict := W.sourceIndex_strict
  fullSigns := W.fullSigns
  epsilon_quarter := W.epsilon_quarter
  bounds := by
    intro j
    have h := W.bounds j
    exact ⟨h.u_tol,h.eta_tol,h.zeta_tol,h.epsilon_tol.trans_le (min_le_left _ _),
      h.u_scale,h.eta_ratio_scale,h.zeta_scale,h.epsilon_scale⟩

namespace PhysicalLimit
variable {hk : 0 < k} (L : PhysicalLimit (alpha := alpha) hk)

/-- The uniform complete control bound is used only after the same
actual family has been selected. Its finite prefix is included. -/
theorem finiteReceiverCutRow_variational_sqrt_bound (strip : FullStripLift k)
    {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness (sourceCutTolerances hk strip alpha T) L.sequence)
    (C : EndpointCalibration k) :
    ∃ B : ℝ, 0 < B ∧ ∀ j x,
      |(L.sequence.model j).finiteReceiverCutRow hk x-
        L.sourceVariationalRow strip W.epsilon_quarter W.fullSigns C j x| ≤
          B*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x) := by
  obtain ⟨A,hA,herror⟩ := sourceCut_variational_uniform_error hk strip alpha C
  obtain ⟨D,hD,hsize⟩ := L.normalizedCurrentControlSize_uniform_bound
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hDD : D ≤ D^2 := by linarith only [mul_nonneg hD0.le (sub_nonneg.mpr hD)]
  refine ⟨A*D,mul_pos (lt_of_lt_of_le zero_lt_one hA) hD0,?_⟩
  intro j x
  have hsqrt : Real.sqrt ((L.sequence.model j).normalizedCurrentControlSize hk x) ≤
      D*Real.sqrt (stateSq x) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hD0.le (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt ((L.sequence.model j).normalizedCurrentControlSize_nonnegative hk x),
      mul_pow,Real.sq_sqrt (stateSq_nonneg x)]
    exact (hsize j x).trans (mul_le_mul_of_nonneg_right hDD (stateSq_nonneg x))
  have h := herror (L.sequence.parameters j) (L.sequence.model j) (W.fullSigns j)
    (W.epsilon_quarter j) ((W.bounds j).epsilon_tol.trans_le (min_le_right _ _)) x
  calc
    _ ≤ A*Real.sqrt (L.sequence.parameters j).u*
        Real.sqrt ((L.sequence.model j).normalizedCurrentControlSize hk x) := h
    _ ≤ A*Real.sqrt (L.sequence.parameters j).u*(D*Real.sqrt (stateSq x)) :=
      mul_le_mul_of_nonneg_left hsqrt
        (mul_nonneg (le_trans zero_le_one hA) (Real.sqrt_nonneg _))
    _ = A*D*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x) := by ring

/-- Original physical cut versus the original normalized cap, on every
complete state and every index of this one actual family. -/
theorem finiteReceiverCutRow_sqrt_bound (strip : FullStripLift k)
    {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness (sourceCutTolerances hk strip alpha T) L.sequence)
    (C : EndpointCalibration k)
    (hwidth : ∀ j, (L.sequence.parameters j).epsilon ≤
      Real.sqrt (L.sequence.parameters j).u) :
    ∃ B : ℝ, 0 < B ∧ ∀ j x,
      |(L.sequence.model j).finiteReceiverCutRow hk x+
        (1-alpha)*(L.sequence.model j).normalizedCap hk x (sourceState C alpha)| ≤
          B*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x) := by
  obtain ⟨A,hA,hactual⟩ := L.finiteReceiverCutRow_variational_sqrt_bound strip W C
  obtain ⟨B,hB,hvariation⟩ := L.sourceVariationalRow_sqrt_bound strip
    W.epsilon_quarter W.fullSigns C hwidth
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro j x
  let V := L.sourceVariationalRow strip W.epsilon_quarter W.fullSigns C j x
  let F := (1-alpha)*(L.sequence.model j).normalizedCap hk x (sourceState C alpha)
  have hid : (L.sequence.model j).finiteReceiverCutRow hk x+F=
      ((L.sequence.model j).finiteReceiverCutRow hk x-V)+(V+F) := by ring
  change |(L.sequence.model j).finiteReceiverCutRow hk x+F| ≤ _
  rw [hid]
  calc
    _ ≤ |(L.sequence.model j).finiteReceiverCutRow hk x-V|+|V+F| := abs_add_le _ _
    _ ≤ A*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x)+
        B*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x) :=
      add_le_add (hactual j x) (hvariation j x)
    _ = (A+B)*Real.sqrt (L.sequence.parameters j).u*Real.sqrt (stateSq x) := by ring

end PhysicalLimit
end RitzPk.Completion.Planar
