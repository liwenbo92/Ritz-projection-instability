import RitzPk.Completion.Planar.EtaStationaryBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem stateFDerivative_coefficient_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : PlanarState k alpha,
      coefficientSq (lineDerivative x.1.val) ≤ C*stateSq x := by
  let L := (lineDerivativeLinear k).comp (stateBlockLinear k alpha 0)
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := PlanarState k alpha) (trialStateCoefficientAction k alpha)
    (pullAction (trialLineCoefficientAction k) L)
    trialStateCoefficientAction_symmetric trialStateCoefficientAction_positive
  exact ⟨C,hC,fun x => by
    simpa only [pullAction_apply,trialLineCoefficientAction_diagonal,
      trialStateCoefficientAction_diagonal] using! hbound x⟩

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

theorem retainedRootTrace_F_normalized (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U=R.normalizedRoot hk x) :
    R.retainedRootTrace hk U 0=x.1.val := by
  rw [R.retainedRootTrace_normalizedRoot hk x U hU 0]
  rfl

/-- Exact displacement from the physical center to the original
characteristic center, including the raw common child constant. -/
theorem characteristicMismatch_center_shift (U : R.geometry.Gauge R.traceGeometry k) :
    R.characteristicMismatch hk U=R.retainedCollarMismatch hk U 0+
      ((1-alpha)*p.eta) • lineDerivative (R.retainedRootTrace hk U 0) := by
  have hc : collarGeometricCenter (literalCollarEdge p 0)
      (literalCollarDisplacement alpha p 0)=physicalTrialCenter alpha p.eta := by
    rw [literalCollar_center R.positive 0,physicalEdgeCenter_formula R.positive 0]
    norm_num
  rw [R.characteristicMismatch_retainedVelocity hk U]
  unfold retainedCollarMismatch materialStripMismatch characteristicVelocity
  rw [hc]
  simp only [physicalTrialCenter,add_smul]
  abel

theorem characteristicMismatch_square_bound (U : R.geometry.Gauge R.traceGeometry k) :
    coefficientSq (R.characteristicMismatch hk U) ≤
      2*(coefficientSq (R.retainedCollarMismatch hk U 0)+
        ((1-alpha)*p.eta)^2*coefficientSq (lineDerivative (R.retainedRootTrace hk U 0))) := by
  rw [R.characteristicMismatch_center_shift hk U]
  simpa only [coefficientSq_smul] using coefficientSq_add_le
    (R.retainedCollarMismatch hk U 0)
    (((1-alpha)*p.eta) • lineDerivative (R.retainedRootTrace hk U 0))

end PhysicalModel

/-- Every characteristic coefficient is controlled at the actual
stationary minimizer with a constant chosen before eta. The only later
requirement is the explicitly selected positive final-width threshold. -/
theorem characteristicMismatch_eta_uniform (hk : 0 < k) (ha : 0 < alpha)
    (ha' : alpha < 2/3) {u : ℝ} (hu : 0 < u)
    (V : RealAction (PlanarState k alpha)) (hV : actionPSD V) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Parameters), Positive alpha p → p.u=u →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
        ∀ (q : Parameters), q.u=u → q.eta=p.eta →
        ∀ (R : PhysicalModel alpha q), q.epsilon ≤ delta →
          actionLE (R.normalizedCap hk) V → ∀ x : PlanarState k alpha,
          coefficientSq (R.characteristicMismatch hk (R.normalizedMinimizer hk x)) ≤
            C*(q.eta/u)*stateSq x := by
  obtain ⟨Cenergy,hCenergy,henergy⟩ :=
    normalizedMinimizer_energy_velocity_eta_uniform hk hu V hV
  obtain ⟨Croot,hCroot,hroot⟩ := normalizedRootTrace_stateSq_bound (alpha := alpha) hk u
  obtain ⟨Cderiv,hCderiv,hderiv⟩ := stateFDerivative_coefficient_bound (k := k) (alpha := alpha)
  obtain ⟨Cstrip,hCstrip,hstrip⟩ := stripPair_controls_coefficientSq hk
  let D : ℝ := 2*u⁻¹*Cenergy+Croot
  let K : ℝ := 2*u*(Cstrip*(1-alpha)*D+(1-alpha)^2*Cderiv)
  have ha0 : 0 ≤ 1-alpha := by linarith
  have hCstrip0 : 0 ≤ Cstrip := le_trans zero_le_one hCstrip
  have hCderiv0 : 0 ≤ Cderiv := le_trans zero_le_one hCderiv
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro p hp hpu
  obtain ⟨de,hde,hde6,hebound⟩ := henergy p hp hpu
  obtain ⟨dl,hdl,hdl6,hlbound⟩ := sourceMidpointLeadingTotal_last_width_bound hk hp
  refine ⟨min de dl,lt_min hde hdl,(min_le_left _ _).trans hde6,?_⟩
  intro q hqu heta R he hcap x
  let U := R.normalizedMinimizer hk x
  have hE := (hebound q hqu heta R (he.trans (min_le_left _ _)) hcap x).1
  have hL := hlbound q (hqu.trans hpu.symm) heta R (he.trans (min_le_right _ _)) U
  have hroot' : (∑ e : Fin 4, coefficientSq (R.retainedRootTrace hk U e)) ≤ Croot*stateSq x := by
    simpa only [U,R.retainedRootTrace_normalizedRoot hk x
      (R.normalizedMinimizer hk x) (R.normalizedMinimizer_root hk x),hqu] using hroot x
  have hret : R.receiverRetainedEnergy U/q.epsilon ≤ (u⁻¹*Cenergy)*stateSq x := by
    calc
      _ ≤ u⁻¹*R.normalizedMinimizerEnergy hk x := by
        simpa only [U,PhysicalModel.normalizedMinimizerEnergy,hqu] using R.retained_normalized_le_bare hk U
      _ ≤ u⁻¹*(Cenergy*stateSq x) := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hu.le)
      _ = _ := by ring
  have hleading : R.sourceMidpointLeadingTotal hk U ≤ D*stateSq x := by
    dsimp [D]
    nlinarith
  have hM : coefficientSq (R.retainedCollarMismatch hk U 0) ≤
      Cstrip*((1-alpha)*q.eta)*(D*stateSq x) := by
    calc
      _ ≤ Cstrip*stripPair k (R.retainedCollarMismatch hk U 0) (R.retainedCollarMismatch hk U 0) := hstrip _
      _ ≤ Cstrip*(((1-alpha)*q.eta)*R.sourceMidpointLeadingTotal hk U) :=
        mul_le_mul_of_nonneg_left (R.retainedMismatch_F_penalty hk U) hCstrip0
      _ = (Cstrip*((1-alpha)*q.eta))*R.sourceMidpointLeadingTotal hk U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hleading
        (mul_nonneg hCstrip0 (mul_nonneg ha0 R.positive.eta_pos.le))
  have hderiv' : coefficientSq (lineDerivative (R.retainedRootTrace hk U 0)) ≤ Cderiv*stateSq x := by
    rw [R.retainedRootTrace_F_normalized hk x U (R.normalizedMinimizer_root hk x)]
    exact hderiv x
  have heta2 : q.eta^2 ≤ q.eta := by nlinarith [R.positive.eta_pos,R.positive.eta_lt]
  have hshift : ((1-alpha)*q.eta)^2*coefficientSq (lineDerivative (R.retainedRootTrace hk U 0)) ≤
      ((1-alpha)^2*q.eta*Cderiv)*stateSq x := by
    calc
      _ ≤ ((1-alpha)*q.eta)^2*(Cderiv*stateSq x) :=
        mul_le_mul_of_nonneg_left hderiv' (sq_nonneg _)
      _ = ((1-alpha)^2*Cderiv*stateSq x)*q.eta^2 := by ring
      _ ≤ ((1-alpha)^2*Cderiv*stateSq x)*q.eta :=
        mul_le_mul_of_nonneg_left heta2
          (mul_nonneg (mul_nonneg (sq_nonneg _) hCderiv0) (stateSq_nonneg x))
      _ = _ := by ring
  calc
    _ ≤ 2*(coefficientSq (R.retainedCollarMismatch hk U 0)+
        ((1-alpha)*q.eta)^2*coefficientSq (lineDerivative (R.retainedRootTrace hk U 0))) :=
      R.characteristicMismatch_square_bound hk U
    _ ≤ 2*(Cstrip*((1-alpha)*q.eta)*(D*stateSq x)+
        ((1-alpha)^2*q.eta*Cderiv)*stateSq x) :=
      mul_le_mul_of_nonneg_left (add_le_add hM hshift) (by norm_num)
    _ = K*(q.eta/u)*stateSq x := by dsimp [K]; field_simp [hu.ne']
    _ ≤ max 1 K*(q.eta/u)*stateSq x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg R.positive.eta_pos.le hu.le))
      (stateSq_nonneg x)

/-- This budget is selected after the actual coefficient constant and
u, before eta. It does not infer C(u)*sqrt(eta/u) from eta/u alone. -/
def characteristicEtaBudget (C u tolerance : ℝ) : ℝ := u*(tolerance/C)^2

theorem characteristicEtaBudget_positive {C u tolerance : ℝ}
    (hC : 0 < C) (hu : 0 < u) (ht : 0 < tolerance) :
    0 < characteristicEtaBudget C u tolerance :=
  mul_pos hu (sq_pos_of_ne_zero (div_pos ht hC).ne')

theorem characteristicEtaBudget_pays {C u tolerance eta : ℝ}
    (hC : 0 < C) (hu : 0 < u) (ht : 0 ≤ tolerance) (heta : 0 ≤ eta)
    (hbudget : eta ≤ characteristicEtaBudget C u tolerance) :
    C*Real.sqrt (eta/u) ≤ tolerance := by
  have hratio : eta/u ≤ (tolerance/C)^2 :=
    (div_le_iff₀ hu).mpr (by simpa only [characteristicEtaBudget,mul_comm] using hbudget)
  have hsqrt : (C*Real.sqrt (eta/u))^2 ≤ tolerance^2 := by
    rw [mul_pow,Real.sq_sqrt (div_nonneg heta hu.le)]
    calc
      _ ≤ C^2*(tolerance/C)^2 := mul_le_mul_of_nonneg_left hratio (sq_nonneg C)
      _ = _ := by field_simp [hC.ne']
  exact (sq_le_sq₀ (mul_nonneg hC.le (Real.sqrt_nonneg _)) ht).mp hsqrt

end RitzPk.Completion.Planar
