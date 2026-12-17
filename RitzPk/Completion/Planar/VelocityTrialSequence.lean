import RitzPk.Completion.Planar.VelocityTrialRemainder
import RitzPk.Completion.Planar.VelocityLowerBound
import RitzPk.Completion.Planar.OrderedPhysicalWitness

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

/-- All geometric and analytic choices precede the final width, the
actual physical model, and every complete input. -/
theorem normalizedVelocityTrial_final_threshold (hk : 0 < k)
    (strip : FullStripLift k) (u eta zeta tau : ℝ) (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/4 ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p),
      ∀ hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon,
        p.u=u → p.eta=eta → p.zeta=zeta → p.epsilon < delta →
        ∀ he : p.epsilon ≤ 1/4, ∀ x v : PlanarState k alpha, ∀ c : ℝ,
          let U := R.normalizedVelocityTrial hk strip he hsg x v c
          (p.u/p.epsilon)*(R.response k hk).bare U U ≤
            p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c+
              tau*velocityInputSq (x,v,c) := by
  classical
  by_cases hex : ∃ q : Parameters, q.u=u ∧ q.eta=eta ∧ q.zeta=zeta ∧
      0 < q.epsilon ∧ FullSigns alpha q.u q.eta q.zeta q.epsilon
  · obtain ⟨q,hqu,hqeta,hqzeta,hq,hqsg⟩ := hex
    obtain ⟨C,hC,hbound⟩ := normalizedVelocityTrial_bare_ordered_upper hk strip q hq hqsg
    have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
    refine ⟨min q.epsilon (min (1/4) (tau/C)),
      lt_min hq (lt_min (by norm_num) (div_pos htau hC0)),
      (min_le_right _ _).trans (min_le_left _ _),?_⟩
    intro p R hsg hpu hpeta hpzeta hedelta he x v c
    have heq : p.epsilon < q.epsilon := hedelta.trans_le (min_le_left _ _)
    have hepay : p.epsilon < tau/C :=
      (hedelta.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hpay : C*p.epsilon ≤ tau := by
      have h := (lt_div_iff₀ hC0).mp hepay
      simpa only [mul_comm] using h.le
    exact (hbound p R hsg (hpu.trans hqu.symm) (hpeta.trans hqeta.symm)
      (hpzeta.trans hqzeta.symm) heq he x v c).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hpay (velocityInputSq_nonnegative _)) _)
  · refine ⟨1/4,by norm_num,le_rfl,?_⟩
    intro p R hsg hpu hpeta hpzeta
    exact (hex ⟨p,hpu,hpeta,hpzeta,R.positive.epsilon_pos,hsg⟩).elim

/-- The same actual cap construction pays every complete trial input,
while retaining arbitrary additional ordered tolerances and every
characteristic/contact certificate. No new cap witness is chosen after
the budgets have been fixed. -/
theorem physicalCapPreparation_velocity_trial_exists (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) (T : OrderedPhysicalTolerances) :
    ∃ (C : PreparedPhysicalCaps (alpha := alpha) hk) (K : ℕ → ℝ),
    ∃ (hsigns : ∀ j, FullSigns alpha (C.sequence.parameters j).u
        (C.sequence.parameters j).eta (C.sequence.parameters j).zeta (C.sequence.parameters j).epsilon)
      (hquarters : ∀ j, (C.sequence.parameters j).epsilon ≤ 1/4),
      (∀ j, OrderedPhysicalBounds T j (C.sequence.parameters j)) ∧
      (∀ j, 1 ≤ K j) ∧
      (∀ j x, coefficientSq ((C.sequence.model j).characteristicMismatch hk
          ((C.sequence.model j).normalizedMinimizer hk x)) ≤
        (K j)^2*((C.sequence.parameters j).eta/(C.sequence.parameters j).u)*stateSq x) ∧
      (∀ j, K j*Real.sqrt ((C.sequence.parameters j).eta/(C.sequence.parameters j).u) ≤
        physicalSequenceScale j) ∧
      (∀ j t, t ∈ Icc (0:ℝ) 1 →
        |((C.sequence.parameters j).eta/3)*(11/4-2*((C.sequence.parameters j).u+
          (1-(C.sequence.parameters j).u)*t))| ≤ physicalSequenceScale j) ∧
      (∀ j x v c,
        let p := C.sequence.parameters j
        let R := C.sequence.model j
        let U := R.normalizedVelocityTrial hk strip (hquarters j) (hsigns j) x v c
        (p.u/p.epsilon)*(R.response k hk).bare U U ≤
          p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c+
            physicalSequenceScale j*velocityInputSq (x,v,c)) ∧
      (∀ j x (U : (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k),
        ((C.sequence.model j).response k hk).root U=(C.sequence.model j).normalizedRoot hk x →
        (C.sequence.model j).normalizedLeadingMinimum hk U ≤
          (1+physicalSequenceScale j)*(((C.sequence.parameters j).u/(C.sequence.parameters j).epsilon)*
            ((C.sequence.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x) := by
  have hthreshold (j : ℕ) (u eta zeta : ℝ) :=
    normalizedVelocityTrial_final_threshold (alpha := alpha) hk strip u eta zeta
      (physicalSequenceScale j) (physicalSequenceScale_pos j)
  choose delta hdelta hdeltaquarter hbound using hthreshold
  have hlowerthreshold (j : ℕ) (u eta : ℝ) :=
    normalizedLeadingMinimum_final_threshold (alpha := alpha) hk u eta
      (physicalSequenceScale j) (physicalSequenceScale_pos j)
  choose lowerDelta hlowerDelta hlowerSixth hlowerBound using hlowerthreshold
  let T' : OrderedPhysicalTolerances := {
    uTol := T.uTol
    uTol_pos := T.uTol_pos
    etaTol := T.etaTol
    etaTol_pos := T.etaTol_pos
    zetaTol := T.zetaTol
    zetaTol_pos := T.zetaTol_pos
    epsilonTol := fun j u eta zeta => min (T.epsilonTol j u eta zeta)
      (min (delta j u eta zeta) (lowerDelta j u eta))
    epsilonTol_pos := fun j u eta zeta hu heta hzeta =>
      lt_min (T.epsilonTol_pos j u eta zeta hu heta hzeta)
        (lt_min (hdelta j u eta zeta) (hlowerDelta j u eta)) }
  obtain ⟨C,K,hsigns,hquarters,hbounds,hK,hchar,hpay,hcontact⟩ :=
    physicalCapPreparation_characteristic_exists hk ha ha' hgeometry strip T'
  refine ⟨C,K,hsigns,hquarters,?_,hK,hchar,hpay,hcontact,?_,?_⟩
  · intro j
    have hb := hbounds j
    exact ⟨hb.u_tol,hb.eta_tol,hb.zeta_tol,
      hb.epsilon_tol.trans_le (min_le_left _ _),hb.u_scale,hb.eta_ratio_scale,
      hb.zeta_scale,hb.epsilon_scale⟩
  · intro j x v c
    exact hbound j (C.sequence.parameters j).u (C.sequence.parameters j).eta
      (C.sequence.parameters j).zeta (C.sequence.parameters j) (C.sequence.model j)
      (hsigns j) rfl rfl rfl
      (((hbounds j).epsilon_tol.trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
      (hquarters j) x v c
  · intro j x U hU
    exact hlowerBound j (C.sequence.parameters j).u (C.sequence.parameters j).eta
      (C.sequence.parameters j) (C.sequence.model j) rfl rfl
      (((hbounds j).epsilon_tol.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)) x U hU

/-- Whole-matrix compactness comes after all actual trial and penalty
budgets. The one subsequence retains every full-state quantifier. -/
theorem physicalCapPreparation_velocity_trial_limit_exists_ordered (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) (T : OrderedPhysicalTolerances) :
    ∃ (C : PreparedPhysicalCaps (alpha := alpha) hk) (P : RealAction (PlanarState k alpha))
      (K : ℕ → ℝ),
    ∃ (hsigns : ∀ j, FullSigns alpha (C.sequence.parameters j).u
        (C.sequence.parameters j).eta (C.sequence.parameters j).zeta (C.sequence.parameters j).epsilon)
      (hquarters : ∀ j, (C.sequence.parameters j).epsilon ≤ 1/4),
      actionSymmetric P ∧ actionPSD P ∧ actionLE P C.V ∧
      (∀ x y, Tendsto (fun j => (C.sequence.model j).normalizedCap hk x y)
        atTop (𝓝 (P x y))) ∧
      (∀ j, 1 ≤ K j) ∧
      (∀ j x, coefficientSq ((C.sequence.model j).characteristicMismatch hk
          ((C.sequence.model j).normalizedMinimizer hk x)) ≤
        (K j)^2*((C.sequence.parameters j).eta/(C.sequence.parameters j).u)*stateSq x) ∧
      (∀ j, K j*Real.sqrt ((C.sequence.parameters j).eta/(C.sequence.parameters j).u) ≤
        physicalSequenceScale j) ∧
      (∀ j t, t ∈ Icc (0:ℝ) 1 →
        |((C.sequence.parameters j).eta/3)*(11/4-2*((C.sequence.parameters j).u+
          (1-(C.sequence.parameters j).u)*t))| ≤ physicalSequenceScale j) ∧
      (∀ j x v c,
        let p := C.sequence.parameters j
        let R := C.sequence.model j
        let U := R.normalizedVelocityTrial hk strip (hquarters j) (hsigns j) x v c
        (p.u/p.epsilon)*(R.response k hk).bare U U ≤
          p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c+
            physicalSequenceScale j*velocityInputSq (x,v,c)) ∧
      (∀ j x (U : (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k),
        ((C.sequence.model j).response k hk).root U=(C.sequence.model j).normalizedRoot hk x →
        (C.sequence.model j).normalizedLeadingMinimum hk U ≤
          (1+physicalSequenceScale j)*(((C.sequence.parameters j).u/(C.sequence.parameters j).epsilon)*
            ((C.sequence.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x) ∧
      Nonempty (OrderedPhysicalWitness T C.sequence) := by
  obtain ⟨C,K,hsigns,hquarters,hbounds,hK,hchar,hpay,hcontact,htrial,hlower⟩ :=
    physicalCapPreparation_velocity_trial_exists hk ha ha' hgeometry strip T
  obtain ⟨sigma,hsigma,P,hPs,hP,hPV,hconv⟩ := C.cap_subsequence hk
  refine ⟨C.reindex hk sigma hsigma.tendsto_atTop,P,fun j => K (sigma j),
    (fun j => hsigns (sigma j)),(fun j => hquarters (sigma j)),hPs,hP,hPV,hconv,
    (fun j => hK (sigma j)),(fun j x => hchar (sigma j) x),?_,?_,?_,?_,?_⟩
  · intro j
    exact (hpay (sigma j)).trans (physicalSequenceScale_subsequence hsigma j)
  · intro j t ht
    exact (hcontact (sigma j) t ht).trans (physicalSequenceScale_subsequence hsigma j)
  · intro j x v c
    exact (htrial (sigma j) x v c).trans
      (add_le_add_right
        (mul_le_mul_of_nonneg_right (physicalSequenceScale_subsequence hsigma j)
          (velocityInputSq_nonnegative (x,v,c))) _)
  · intro j x U hU
    have h := hlower (sigma j) x U hU
    have hscale := physicalSequenceScale_subsequence hsigma j
    have hE : 0 ≤ ((C.sequence.parameters (sigma j)).u/(C.sequence.parameters (sigma j)).epsilon)*
        ((C.sequence.model (sigma j)).response k hk).bare U U :=
      mul_nonneg
        (div_nonneg (C.sequence.model (sigma j)).positive.u_pos.le
          (C.sequence.model (sigma j)).positive.epsilon_pos.le)
        (actionPositive_psd _ ((C.sequence.model (sigma j)).response k hk).barePos U)
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add_right hscale 1) hE)
      (mul_le_mul_of_nonneg_right hscale (stateSq_nonneg x)))

  · exact ⟨(OrderedPhysicalWitness.ofBounds hbounds hsigns hquarters).reindex sigma hsigma⟩

theorem physicalCapPreparation_velocity_trial_limit_exists (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) :
    ∃ (C : PreparedPhysicalCaps (alpha := alpha) hk) (P : RealAction (PlanarState k alpha))
      (K : ℕ → ℝ),
    ∃ (hsigns : ∀ j, FullSigns alpha (C.sequence.parameters j).u
        (C.sequence.parameters j).eta (C.sequence.parameters j).zeta (C.sequence.parameters j).epsilon)
      (hquarters : ∀ j, (C.sequence.parameters j).epsilon ≤ 1/4),
      actionSymmetric P ∧ actionPSD P ∧ actionLE P C.V ∧
      (∀ x y, Tendsto (fun j => (C.sequence.model j).normalizedCap hk x y)
        atTop (𝓝 (P x y))) ∧
      (∀ j, 1 ≤ K j) ∧
      (∀ j x, coefficientSq ((C.sequence.model j).characteristicMismatch hk
          ((C.sequence.model j).normalizedMinimizer hk x)) ≤
        (K j)^2*((C.sequence.parameters j).eta/(C.sequence.parameters j).u)*stateSq x) ∧
      (∀ j, K j*Real.sqrt ((C.sequence.parameters j).eta/(C.sequence.parameters j).u) ≤
        physicalSequenceScale j) ∧
      (∀ j t, t ∈ Icc (0:ℝ) 1 →
        |((C.sequence.parameters j).eta/3)*(11/4-2*((C.sequence.parameters j).u+
          (1-(C.sequence.parameters j).u)*t))| ≤ physicalSequenceScale j) ∧
      (∀ j x v c,
        let p := C.sequence.parameters j
        let R := C.sequence.model j
        let U := R.normalizedVelocityTrial hk strip (hquarters j) (hsigns j) x v c
        (p.u/p.epsilon)*(R.response k hk).bare U U ≤
          p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c+
            physicalSequenceScale j*velocityInputSq (x,v,c)) ∧
      (∀ j x (U : (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k),
        ((C.sequence.model j).response k hk).root U=(C.sequence.model j).normalizedRoot hk x →
        (C.sequence.model j).normalizedLeadingMinimum hk U ≤
          (1+physicalSequenceScale j)*(((C.sequence.parameters j).u/(C.sequence.parameters j).epsilon)*
            ((C.sequence.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x) := by
  obtain ⟨C,P,K,hsigns,hquarters,hPs,hP,hPV,hcap,hK,hchar,hpay,hcontact,hupper,hlower,_⟩ :=
    physicalCapPreparation_velocity_trial_limit_exists_ordered hk ha ha' hgeometry strip
      OrderedPhysicalTolerances.unit
  exact ⟨C,P,K,hsigns,hquarters,hPs,hP,hPV,hcap,hK,hchar,hpay,hcontact,hupper,hlower⟩

end RitzPk.Completion.Planar
