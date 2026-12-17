import RitzPk.Completion.Planar.BellmanBase

/-!
# Exact cap/child cancellation at the original physical minimizer

The stationary response equation is expanded on its genuine minimizing
field. In dimension two both original child weights equal one. The
central child trace is exactly x+epsilon*v for the original normalized
velocity, so its cap load cancels the root cap to first order.

The remaining receiver cap load and epsilon times the velocity cap are
nonnegative. Consequently the normalized actual bare energy is bounded
by the mixed cap pairing, and cap domination gives the full quadratic
energy/control inequality without a spurious inverse-epsilon loss.
No physical asymptotics, row producer or limiting certificate is used.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def normalizedReceiverTrace (U : R.geometry.Gauge R.traceGeometry k) : PlanarState k alpha :=
  R.normalizedTrace hk ((R.response k hk).child (R.childIndex 1) U)

def normalizedMinimizerEnergy (x : PlanarState k alpha) : ℝ :=
  (p.u/p.epsilon)*(R.response k hk).bare
    (R.normalizedMinimizer hk x) (R.normalizedMinimizer hk x)

theorem normalizedMinimizerEnergy_nonnegative (x : PlanarState k alpha) :
    0 ≤ R.normalizedMinimizerEnergy hk x :=
  mul_nonneg (div_nonneg R.positive.u_pos.le R.positive.epsilon_pos.le)
    (actionPositive_psd (R.response k hk).bare (R.response k hk).barePos _)

/-- The original full loaded energy, with both actual child weights
computed from d=2. No receiver geometry or local minimizer premise is
needed for this exact load identity. -/
theorem loaded_two_child_split (A : RealAction (R.geometry.Trace R.traceGeometry k))
    (U : R.geometry.Gauge R.traceGeometry k) :
    (R.response k hk).loaded A U U=(R.response k hk).bare U U+
      A ((R.response k hk).child (R.childIndex 0) U) ((R.response k hk).child (R.childIndex 0) U)+
      A ((R.response k hk).child (R.childIndex 1) U) ((R.response k hk).child (R.childIndex 1) U) := by
  have hweight (i : Fin R.geometry.count) : (R.response k hk).weight i=1 := by
    change (R.geometry.child i).ratio^(2-2)=1
    simp
  have hsum : (∑ i : Fin R.geometry.count, (R.response k hk).weight i*
      A ((R.response k hk).child i U) ((R.response k hk).child i U))=
      ∑ i : Fin 2, A ((R.response k hk).child (R.childIndex i) U)
        ((R.response k hk).child (R.childIndex i) U) := by
    apply Fintype.sum_equiv R.childIndex.symm
    intro i
    rw [hweight,R.childIndex.apply_symm_apply,one_mul]
  rw [ResponseFrame.loaded_apply,hsum,Fin.sum_univ_two]
  ring

theorem normalizedCap_normalizedTrace (x y : R.geometry.Trace R.traceGeometry k) :
    R.normalizedCap hk (R.normalizedTrace hk x) (R.normalizedTrace hk y)=
      p.u*(R.response k hk).stationaryResponse.S x y := by
  rw [R.normalizedCap_apply,R.normalizedRoot_normalizedTrace,R.normalizedRoot_normalizedTrace]

theorem normalizedCentralTrace_update (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k) :
    R.normalizedTrace hk ((R.response k hk).child (R.childIndex 0) U)=
      x+p.epsilon • R.normalizedCentralVelocity hk x U := by
  unfold normalizedCentralVelocity
  rw [smul_smul,mul_inv_cancel₀ R.positive.epsilon_pos.ne',one_smul]
  change _=x+(R.normalizedTrace hk ((R.response k hk).child (R.childIndex 0) U)-x)
  abel

theorem normalizedMinimizer_loaded_eq_cap (x : PlanarState k alpha) :
    (R.response k hk).loaded (R.response k hk).stationaryResponse.S
      (R.normalizedMinimizer hk x) (R.normalizedMinimizer hk x)=
      (R.response k hk).stationaryResponse.S (R.normalizedRoot hk x) (R.normalizedRoot hk x) := by
  have h := congrArg (fun A : RealAction (R.geometry.Trace R.traceGeometry k) =>
    A (R.normalizedRoot hk x) (R.normalizedRoot hk x)) (R.response k hk).stationaryResponse.fixed
  exact h

/-- Exact equality of the actual bare energy and the two actual cap
loads to the root cap, before any term is dropped. -/
theorem normalizedMinimizer_energy_balance (x : PlanarState k alpha) :
    p.u*(R.response k hk).bare (R.normalizedMinimizer hk x) (R.normalizedMinimizer hk x)+
      R.normalizedCap hk
        (R.normalizedTrace hk ((R.response k hk).child (R.childIndex 0) (R.normalizedMinimizer hk x)))
        (R.normalizedTrace hk ((R.response k hk).child (R.childIndex 0) (R.normalizedMinimizer hk x)))+
      R.normalizedCap hk (R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x))
        (R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x))=
      R.normalizedCap hk x x := by
  have h := congrArg (fun a : ℝ => p.u*a) (R.normalizedMinimizer_loaded_eq_cap hk x)
  simp only [R.loaded_two_child_split hk,mul_add] at h
  simpa only [normalizedReceiverTrace,R.normalizedCap_apply,
    R.normalizedRoot_normalizedTrace] using h

/-- This exact cancellation uses the original stationary minimizer,
normalized cap and full central velocity definitions. -/
theorem normalizedMinimizer_energy_cancellation (x : PlanarState k alpha) :
    R.normalizedMinimizerEnergy hk x+
      R.normalizedCap hk (R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x))
        (R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x))/p.epsilon+
      p.epsilon*R.normalizedCap hk
        (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x))
        (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x))=
      -2*R.normalizedCap hk x (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)) := by
  let U := R.normalizedMinimizer hk x
  let v := R.normalizedCentralVelocity hk x U
  let y := R.normalizedReceiverTrace hk U
  have hbalance := R.normalizedMinimizer_energy_balance hk x
  simp only [R.normalizedCentralTrace_update hk x (R.normalizedMinimizer hk x)] at hbalance
  rw [action_expand _ (R.normalizedCap_symmetric hk)] at hbalance
  have hcancel : p.u*(R.response k hk).bare U U+R.normalizedCap hk y y+
      p.epsilon^2*R.normalizedCap hk v v= -2*p.epsilon*R.normalizedCap hk x v := by
    change p.u*(R.response k hk).bare U U+
      (R.normalizedCap hk x x+2*p.epsilon*R.normalizedCap hk x v+
        p.epsilon^2*R.normalizedCap hk v v)+R.normalizedCap hk y y=R.normalizedCap hk x x at hbalance
    linarith
  change (p.u/p.epsilon)*(R.response k hk).bare U U+
    R.normalizedCap hk y y/p.epsilon+p.epsilon*R.normalizedCap hk v v= -2*R.normalizedCap hk x v
  calc
    _ = (p.u*(R.response k hk).bare U U+R.normalizedCap hk y y+
        p.epsilon^2*R.normalizedCap hk v v)/p.epsilon := by
      field_simp [R.positive.epsilon_pos.ne'] <;> ring
    _ = (-2*p.epsilon*R.normalizedCap hk x v)/p.epsilon := congrArg (fun z : ℝ => z/p.epsilon) hcancel
    _ = _ := by field_simp [R.positive.epsilon_pos.ne'] <;> ring

/-- Positivity discards only the two nonnegative loads left after the
root/central cancellation, not the central cap before expansion. -/
theorem normalizedMinimizerEnergy_le_mixed (x : PlanarState k alpha) :
    R.normalizedMinimizerEnergy hk x ≤
      -2*R.normalizedCap hk x (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)) := by
  have h := R.normalizedMinimizer_energy_cancellation hk x
  have hr := div_nonneg
    (R.normalizedCap_nonnegative hk (R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x)))
    R.positive.epsilon_pos.le
  have hv := mul_nonneg R.positive.epsilon_pos.le
    (R.normalizedCap_nonnegative hk (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)))
  linarith

theorem normalizedMinimizerEnergy_sq_le_cap (x : PlanarState k alpha) :
    (R.normalizedMinimizerEnergy hk x)^2 ≤
      4*R.normalizedCap hk x x*
        R.normalizedCap hk (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x))
          (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)) := by
  have he := R.normalizedMinimizerEnergy_le_mixed hk x
  have he0 := R.normalizedMinimizerEnergy_nonnegative hk x
  have hsq := mul_le_mul he he he0 (by linarith :
    0 ≤ -2*R.normalizedCap hk x (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)))
  have hcs := action_cauchy_sq (R.normalizedCap hk) (R.normalizedCap_symmetric hk)
    (R.normalizedCap_nonnegative hk) x (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x))
  nlinarith

theorem normalizedMinimizerEnergy_sq_le_upper (V : RealAction (PlanarState k alpha))
    (hV : actionPSD V) (hle : actionLE (R.normalizedCap hk) V) (x : PlanarState k alpha) :
    (R.normalizedMinimizerEnergy hk x)^2 ≤
      4*V x x*V (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x))
        (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)) := by
  have hp := mul_le_mul (hle x)
    (hle (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)))
    (R.normalizedCap_nonnegative hk _) (hV x)
  have he := R.normalizedMinimizerEnergy_sq_le_cap hk x
  nlinarith

end PhysicalModel

/-- The fixed cap upper action is dominated by the complete original
state norm before any physical geometry or minimizing field is chosen. -/
theorem stationaryEnergy_state_mixed_bound (V : RealAction (PlanarState k alpha))
    (hV : actionPSD V) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (p : Parameters) (R : PhysicalModel alpha p) (hk : 0 < k),
      actionLE (R.normalizedCap hk) V → ∀ x : PlanarState k alpha,
        (R.normalizedMinimizerEnergy hk x)^2 ≤ M*stateSq x*
          stateSq (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)) := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := PlanarState k alpha) (trialStateCoefficientAction k alpha) V
    trialStateCoefficientAction_symmetric trialStateCoefficientAction_positive
  have hb (x : PlanarState k alpha) : V x x ≤ C*stateSq x := by
    simpa only [trialStateCoefficientAction_diagonal] using hbound x
  refine ⟨4*C^2,by nlinarith [sq_nonneg (C-1)],?_⟩
  intro p R hk hle x
  have he := R.normalizedMinimizerEnergy_sq_le_upper hk V hV hle x
  have hprod := mul_le_mul (hb x)
    (hb (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)))
    (hV _) (mul_nonneg (le_trans zero_le_one hC) (stateSq_nonneg x))
  nlinarith

end RitzPk.Completion.Planar
