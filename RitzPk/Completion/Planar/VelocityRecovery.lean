import RitzPk.Completion.Planar.VelocityTrialSequence
import RitzPk.Completion.Planar.LegalVelocityLeading

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

/-- Sharp upper and lower estimates on one actual family give the
full legal-velocity bare limit. No minimizing-control subsequence is
needed for this explicit recovery field. -/
theorem normalizedVelocityTrial_bare_tendsto (hk : 0 < k)
    (Q : PhysicalSequence alpha) (strip : FullStripLift k)
    (hsigns : ∀ j, FullSigns alpha (Q.parameters j).u (Q.parameters j).eta
      (Q.parameters j).zeta (Q.parameters j).epsilon)
    (hquarters : ∀ j, (Q.parameters j).epsilon ≤ 1/4)
    (x v : PlanarState k alpha) (hv : LegalVelocity hk x v)
    (hupper : ∀ j,
      let p := Q.parameters j
      let R := Q.model j
      let U := R.normalizedVelocityTrial hk strip (hquarters j) (hsigns j) x v 0
      (p.u/p.epsilon)*(R.response k hk).bare U U ≤
        p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) 0+
          physicalSequenceScale j*velocityInputSq (x,v,0))
    (hlower : ∀ j,
      let p := Q.parameters j
      let R := Q.model j
      let U := R.normalizedVelocityTrial hk strip (hquarters j) (hsigns j) x v 0
      R.normalizedLeadingMinimum hk U ≤
        (1+physicalSequenceScale j)*((p.u/p.epsilon)*(R.response k hk).bare U U)+
          physicalSequenceScale j*stateSq x) :
    Tendsto (fun j =>
      let R := Q.model j
      let U := R.normalizedVelocityTrial hk strip (hquarters j) (hsigns j) x v 0
      ((Q.parameters j).u/(Q.parameters j).epsilon)*(R.response k hk).bare U U)
      atTop (𝓝 (runningCost hk x v)) := by
  let m : ℕ → ℝ := fun j => (Q.parameters j).u*velocityCollarMinimumTotal hk (Q.parameters j)
    (shortScaleInv (Q.parameters j).u x) (shortScaleInv (Q.parameters j).u v) 0
  let E : ℕ → ℝ := fun j =>
    let R := Q.model j
    let U := R.normalizedVelocityTrial hk strip (hquarters j) (hsigns j) x v 0
    ((Q.parameters j).u/(Q.parameters j).epsilon)*(R.response k hk).bare U U
  have hm : Tendsto m atTop (𝓝 (runningCost hk x v)) :=
    normalizedVelocityLeading_tendsto hk Q x v hv
  have hleft : Tendsto
      (fun j => (m j-physicalSequenceScale j*stateSq x)/(1+physicalSequenceScale j))
      atTop (𝓝 (runningCost hk x v)) := by
    have hnum := hm.sub (physicalSequenceScale_zero.mul_const (stateSq x))
    have hden : Tendsto (fun j => (1:ℝ)+physicalSequenceScale j) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add physicalSequenceScale_zero
    simpa only [zero_mul,sub_zero,add_zero,div_one] using!
      hnum.div hden (by norm_num : (1:ℝ)+0 ≠ 0)
  have hright : Tendsto (fun j => m j+physicalSequenceScale j*velocityInputSq (x,v,0))
      atTop (𝓝 (runningCost hk x v)) := by
    simpa only [zero_mul,add_zero] using
      hm.add (physicalSequenceScale_zero.mul_const (velocityInputSq (x,v,0)))
  change Tendsto E atTop (𝓝 (runningCost hk x v))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hleft hright
  · intro j
    have h := hlower j
    dsimp only at h
    rw [PhysicalModel.normalizedVelocityTrial_leading] at h
    have hden : 0 < 1+physicalSequenceScale j := by
      linarith [physicalSequenceScale_pos j]
    apply (div_le_iff₀ hden).mpr
    change m j ≤ (1+physicalSequenceScale j)*E j+physicalSequenceScale j*stateSq x at h
    linarith
  · exact hupper

/-- This is the exact original recovery conclusion on a supplied
actual family whose finite bounds have already been proved. -/
theorem normalizedVelocityTrial_recovery (hk : 0 < k)
    (Q : PhysicalSequence alpha) (P : RealAction (PlanarState k alpha))
    (strip : FullStripLift k)
    (hsigns : ∀ j, FullSigns alpha (Q.parameters j).u (Q.parameters j).eta
      (Q.parameters j).zeta (Q.parameters j).epsilon)
    (hquarters : ∀ j, (Q.parameters j).epsilon ≤ 1/4)
    (hcap : ∀ x y, Tendsto (fun j => (Q.model j).normalizedCap hk x y) atTop (𝓝 (P x y)))
    (hupper : ∀ j x v c,
      let p := Q.parameters j
      let R := Q.model j
      let U := R.normalizedVelocityTrial hk strip (hquarters j) (hsigns j) x v c
      (p.u/p.epsilon)*(R.response k hk).bare U U ≤
        p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c+
          physicalSequenceScale j*velocityInputSq (x,v,c))
    (hlower : ∀ j x (U : (Q.model j).geometry.Gauge (Q.model j).traceGeometry k),
      ((Q.model j).response k hk).root U=(Q.model j).normalizedRoot hk x →
      (Q.model j).normalizedLeadingMinimum hk U ≤
        (1+physicalSequenceScale j)*(((Q.parameters j).u/(Q.parameters j).epsilon)*
          ((Q.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x)
    (x v : PlanarState k alpha) (hv : LegalVelocity hk x v) :
    ∃ U : ∀ j, (Q.model j).geometry.Gauge (Q.model j).traceGeometry k,
      (∀ j, ((Q.model j).response k hk).root (U j)=(Q.model j).normalizedRoot hk x) ∧
      StateConverges (fun j => (Q.model j).normalizedCentralVelocity hk x (U j)) v ∧
      Tendsto (fun j => (Q.model j).finiteResidual hk x (U j)) atTop
        (𝓝 (runningCost hk x v+2*P x v)) := by
  let U := fun j => (Q.model j).normalizedVelocityTrial hk strip (hquarters j) (hsigns j) x v 0
  have hroot (j : ℕ) : ((Q.model j).response k hk).root (U j)=(Q.model j).normalizedRoot hk x :=
    (Q.model j).normalizedVelocityTrial_root hk strip (hquarters j) (hsigns j) x v 0
  have hbare := normalizedVelocityTrial_bare_tendsto hk Q strip hsigns hquarters x v hv
    (fun j => hupper j x v 0) (fun j => hlower j x (U j) (hroot j))
  refine ⟨U,hroot,?_,?_⟩
  · intro block a
    simpa only [U,PhysicalModel.normalizedVelocityTrial_velocity] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => stateCoefficient v block a)
        atTop (𝓝 (stateCoefficient v block a)))
  · have h := (hbare.add ((hcap x v).const_mul 2)).add (Q.epsilon_zero.mul (hcap v v))
    simpa only [U,PhysicalModel.normalizedVelocityTrial_residual,zero_mul,add_zero] using h

/-- One original prepared family and one whole-cap subsequence supply
actual recovery for every complete legal velocity, together with the
same characteristic and contact budgets. No further state-dependent
subsequence or analytic producer is assumed. -/
theorem physicalCapPreparation_recovery_exists_ordered (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) (T : OrderedPhysicalTolerances) :
    ∃ (C : PreparedPhysicalCaps (alpha := alpha) hk) (P : RealAction (PlanarState k alpha))
      (K : ℕ → ℝ),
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
      (∀ j x (U : (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k),
        ((C.sequence.model j).response k hk).root U=(C.sequence.model j).normalizedRoot hk x →
        (C.sequence.model j).normalizedLeadingMinimum hk U ≤
          (1+physicalSequenceScale j)*(((C.sequence.parameters j).u/(C.sequence.parameters j).epsilon)*
            ((C.sequence.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x) ∧
      (∀ x v, LegalVelocity hk x v →
        ∃ U : ∀ j, (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k,
          (∀ j, ((C.sequence.model j).response k hk).root (U j)=
            (C.sequence.model j).normalizedRoot hk x) ∧
          StateConverges (fun j => (C.sequence.model j).normalizedCentralVelocity hk x (U j)) v ∧
          Tendsto (fun j => (C.sequence.model j).finiteResidual hk x (U j)) atTop
            (𝓝 (runningCost hk x v+2*P x v))) ∧
      (∀ x v, LegalVelocity hk x v → 0 ≤ runningCost hk x v+2*P x v) ∧
      Nonempty (OrderedPhysicalWitness T C.sequence) := by
  obtain ⟨C,P,K,hsigns,hquarters,hPs,hP,hPV,hcap,hK,hchar,hpay,hcontact,hupper,hlower,hordered⟩ :=
    physicalCapPreparation_velocity_trial_limit_exists_ordered hk ha ha' hgeometry strip T
  have hrec := normalizedVelocityTrial_recovery hk C.sequence P strip hsigns hquarters
    hcap hupper hlower
  refine ⟨C,P,K,hPs,hP,hPV,hcap,hK,hchar,hpay,hcontact,hlower,hrec,?_,hordered⟩
  intro x v hv
  obtain ⟨U,hroot,hvelocity,hresidual⟩ := hrec x v hv
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hresidual
    (Eventually.of_forall (fun j =>
      (C.sequence.model j).finiteResidual_nonnegative hk x (U j) (hroot j)))

/-- Compatibility with the original recovery statement. The companion
preserves the actual ordered choices and sign proofs for the same family. -/
theorem physicalCapPreparation_recovery_exists (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (hgeometry : GeometryCenter alpha)
    (strip : FullStripLift k) :
    ∃ (C : PreparedPhysicalCaps (alpha := alpha) hk) (P : RealAction (PlanarState k alpha))
      (K : ℕ → ℝ),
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
      (∀ j x (U : (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k),
        ((C.sequence.model j).response k hk).root U=(C.sequence.model j).normalizedRoot hk x →
        (C.sequence.model j).normalizedLeadingMinimum hk U ≤
          (1+physicalSequenceScale j)*(((C.sequence.parameters j).u/(C.sequence.parameters j).epsilon)*
            ((C.sequence.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x) ∧
      (∀ x v, LegalVelocity hk x v →
        ∃ U : ∀ j, (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k,
          (∀ j, ((C.sequence.model j).response k hk).root (U j)=
            (C.sequence.model j).normalizedRoot hk x) ∧
          StateConverges (fun j => (C.sequence.model j).normalizedCentralVelocity hk x (U j)) v ∧
          Tendsto (fun j => (C.sequence.model j).finiteResidual hk x (U j)) atTop
            (𝓝 (runningCost hk x v+2*P x v))) ∧
      (∀ x v, LegalVelocity hk x v → 0 ≤ runningCost hk x v+2*P x v) := by
  obtain ⟨C,P,K,hPs,hP,hPV,hcap,hK,hchar,hpay,hcontact,hlower,hrec,hres,_⟩ :=
    physicalCapPreparation_recovery_exists_ordered hk ha ha' hgeometry strip
      OrderedPhysicalTolerances.unit
  exact ⟨C,P,K,hPs,hP,hPV,hcap,hK,hchar,hpay,hcontact,hlower,hrec,hres⟩

end RitzPk.Completion.Planar
