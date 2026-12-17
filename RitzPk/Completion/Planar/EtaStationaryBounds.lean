import RitzPk.Completion.Planar.EtaLeadingControl

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p)

theorem receiverRetainedEnergy_nonnegative (U : R.geometry.Gauge R.traceGeometry k) :
    0 ≤ R.receiverRetainedEnergy U := by
  unfold receiverRetainedEnergy
  exact Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))

end PhysicalModel

/-- The finite-width constant may depend on eta; it is paid entirely
by the final width threshold, before the later model and arbitrary field. -/
theorem sourceMidpointLeadingTotal_last_width_bound (hk : 0 < k) (hp : Positive alpha p) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (q : Parameters), q.u=p.u → q.eta=p.eta →
      ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
      ∀ (U : R.geometry.Gauge R.traceGeometry k),
        R.sourceMidpointLeadingTotal hk U ≤ 2*(R.receiverRetainedEnergy U/q.epsilon)+
          ∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk U e) := by
  obtain ⟨C,hC,d,hd,hd6,hbound⟩ := sourceMidpoint_physical_uniform_error hk hp
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨min d (1/C),lt_min hd (one_div_pos.mpr hCpos),(min_le_left _ _).trans hd6,?_⟩
  intro q hu heta R he U
  have heC : q.epsilon*C ≤ 1 :=
    (le_div_iff₀ hCpos).mp (he.trans (min_le_right _ _))
  have herr := (abs_le.mp (hbound q hu heta R (he.trans (min_le_left _ _)) U)).1
  have hbase : 0 ≤ R.receiverRetainedEnergy U/q.epsilon+
      ∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk U e) :=
    add_nonneg (div_nonneg (R.receiverRetainedEnergy_nonnegative U) R.positive.epsilon_pos.le)
      (Finset.sum_nonneg (fun _ _ => coefficientSq_nonneg _))
  have hbudget := mul_le_mul_of_nonneg_right heC hbase
  nlinarith

/-- Uniform in eta at fixed u. The whole positive reference tuple is
quantified after A; its eta is used only to select the final width
threshold. Every later zeta,epsilon,model,root state and full field follows. -/
theorem normalizedCentralVelocity_eta_uniform (hk : 0 < k) {u : ℝ} (hu : 0 < u) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (p : Parameters), Positive alpha p → p.u=u →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
        ∀ (q : Parameters), q.u=u → q.eta=p.eta →
        ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
        ∀ (x : PlanarState k alpha) (U : R.geometry.Gauge R.traceGeometry k),
          (R.response k hk).root U=R.normalizedRoot hk x →
          stateSq (R.normalizedCentralVelocity hk x U) ≤
            A*((q.u/q.epsilon)*(R.response k hk).bare U U+stateSq x) := by
  obtain ⟨D,hD,hleading⟩ := normalizedCentralVelocity_leading_eta_uniform (alpha := alpha) hk hu
  obtain ⟨Croot,hCroot,hroot⟩ := normalizedRootTrace_stateSq_bound (alpha := alpha) hk u
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hCroot0 : 0 ≤ Croot := le_trans zero_le_one hCroot
  have huinv : 0 ≤ u⁻¹ := inv_nonneg.mpr hu.le
  refine ⟨max 1 (D*(2*u⁻¹+Croot+1)),le_max_left _ _,?_⟩
  intro p hp hpu
  obtain ⟨delta,hd,hd6,hfinite⟩ := sourceMidpointLeadingTotal_last_width_bound hk hp
  refine ⟨delta,hd,hd6,?_⟩
  intro q hqu heta R he x U hU
  let E : ℝ := (q.u/q.epsilon)*(R.response k hk).bare U U
  let X : ℝ := stateSq x
  let Q : ℝ := ∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk U e)
  have hE0 : 0 ≤ E := mul_nonneg
    (div_nonneg R.positive.u_pos.le R.positive.epsilon_pos.le)
    (actionPositive_psd (R.response k hk).bare (R.response k hk).barePos U)
  have hX0 : 0 ≤ X := stateSq_nonneg x
  have hQ : Q ≤ Croot*X := by
    simpa only [Q,X,R.retainedRootTrace_normalizedRoot hk x U hU,hqu] using hroot x
  have hret : R.receiverRetainedEnergy U/q.epsilon ≤ u⁻¹*E := by
    simpa only [E,hqu] using R.retained_normalized_le_bare hk U
  have hL := hfinite q (hqu.trans hpu.symm) heta R he U
  have hdom : R.sourceMidpointLeadingTotal hk U+X ≤ (2*u⁻¹+Croot+1)*(E+X) := by
    have hcE := mul_nonneg (add_nonneg hCroot0 zero_le_one) hE0
    have huX := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) huinv) hX0
    nlinarith
  calc
    _ ≤ D*(R.sourceMidpointLeadingTotal hk U+X) := hleading q R hqu x U hU
    _ ≤ D*((2*u⁻¹+Croot+1)*(E+X)) := mul_le_mul_of_nonneg_left hdom hD0
    _ = (D*(2*u⁻¹+Croot+1))*(E+X) := by ring
    _ ≤ max 1 (D*(2*u⁻¹+Croot+1))*(E+X) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hE0 hX0)

/-- Actual stationary energy and full velocity bounds with one constant
chosen before eta. An arbitrary C(u,eta) is not promoted to this statement. -/
theorem normalizedMinimizer_energy_velocity_eta_uniform (hk : 0 < k) {u : ℝ} (hu : 0 < u)
    (V : RealAction (PlanarState k alpha)) (hV : actionPSD V) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Parameters), Positive alpha p → p.u=u →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
        ∀ (q : Parameters), q.u=u → q.eta=p.eta →
        ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
          actionLE (R.normalizedCap hk) V → ∀ x : PlanarState k alpha,
          R.normalizedMinimizerEnergy hk x ≤ C*stateSq x ∧
          stateSq (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)) ≤ C*stateSq x := by
  obtain ⟨A,hA,hcontrol⟩ := normalizedCentralVelocity_eta_uniform (alpha := alpha) hk hu
  obtain ⟨M,hM,hmixed⟩ := stationaryEnergy_state_mixed_bound V hV
  let C : ℝ := max 1 (max (M*A+1) (A*(M*A+2)))
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  refine ⟨C,le_max_left _ _,?_⟩
  intro p hp hpu
  obtain ⟨delta,hd,hd6,hvel⟩ := hcontrol p hp hpu
  refine ⟨delta,hd,hd6,?_⟩
  intro q hqu heta R he hcap x
  let E : ℝ := R.normalizedMinimizerEnergy hk x
  let X : ℝ := stateSq x
  let W : ℝ := stateSq (R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x))
  have hE0 : 0 ≤ E := R.normalizedMinimizerEnergy_nonnegative hk x
  have hX0 : 0 ≤ X := stateSq_nonneg x
  have hvelocity : W ≤ A*(E+X) :=
    hvel q hqu heta R he x (R.normalizedMinimizer hk x) (R.normalizedMinimizer_root hk x)
  have hquad : E^2 ≤ (M*A)*X*(E+X) := by
    calc
      _ ≤ M*X*W := hmixed q R hk hcap x
      _ ≤ M*X*(A*(E+X)) := mul_le_mul_of_nonneg_left hvelocity (mul_nonneg hM0 hX0)
      _ = _ := by ring
  have henergy : E ≤ (M*A+1)*X :=
    stationary_quadratic_absorption hE0 hX0 (mul_nonneg hM0 hA0) hquad
  have hv : W ≤ (A*(M*A+2))*X := by
    calc
      _ ≤ A*(E+X) := hvelocity
      _ ≤ A*((M*A+1)*X+X) :=
        mul_le_mul_of_nonneg_left (add_le_add henergy le_rfl) hA0
      _ = _ := by ring
  constructor
  · exact henergy.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hX0)
  · exact hv.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hX0)

end RitzPk.Completion.Planar
