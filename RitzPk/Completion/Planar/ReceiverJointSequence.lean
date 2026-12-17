import RitzPk.Completion.Planar.LegalVelocityLeading
import RitzPk.Completion.Planar.ReceiverAnchoredBounds
import RitzPk.Completion.Planar.ReceiverSharpLimit
import RitzPk.Completion.Planar.PhysicalLimit
import RitzPk.Completion.Planar.OrderedPhysicalWitness
import RitzPk.Completion.Planar.StateCoefficientModel

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ}

def receiverBareEnergyRadius (hk : 0 < k) (alpha u : ℝ) : ℝ :=
  if h : 0 < u ∧ u < 1/8 then
    (receiverSharpTrial_uniform_bare_energy_window (alpha := alpha) hk h.1 h.2).choose
  else 1

theorem receiverBareEnergyRadius_pos (hk : 0 < k) (alpha u : ℝ) :
    0 < receiverBareEnergyRadius hk alpha u := by
  unfold receiverBareEnergyRadius
  split_ifs with h
  · exact (receiverSharpTrial_uniform_bare_energy_window (alpha := alpha) hk h.1 h.2).choose_spec.1
  · exact zero_lt_one

theorem receiverBareEnergyRadius_spec (hk : 0 < k) (alpha u : ℝ)
    (hu : 0 < u) (hu' : u < 1/8) (p : Parameters) (hpu : p.u=u)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (heta : p.eta < receiverBareEnergyRadius hk alpha u)
    (hratio : p.zeta/p.eta < receiverBareEnergyRadius hk alpha u) :
    p.u*matchedEnergy (receiverSharpTrial hk hsg) (receiverSharpTrial hk hsg) < 1 := by
  unfold receiverBareEnergyRadius at heta hratio
  rw [dif_pos ⟨hu,hu'⟩] at heta hratio
  exact (receiverSharpTrial_uniform_bare_energy_window (alpha := alpha) hk hu hu').choose_spec.2
    p hpu hp hsg heta hratio

def sourceReceiverPhysicalTolerances (hk : 0 < k) (alpha : ℝ) : OrderedPhysicalTolerances where
  uTol := fun _ => 1/8
  uTol_pos := fun _ => by norm_num
  etaTol := fun _ u => receiverBareEnergyRadius hk alpha u
  etaTol_pos := fun _ u _ => receiverBareEnergyRadius_pos hk alpha u
  zetaTol := fun _ u eta => eta*receiverBareEnergyRadius hk alpha u
  zetaTol_pos := fun _ u eta _ heta => mul_pos heta (receiverBareEnergyRadius_pos hk alpha u)
  epsilonTol := fun _ u _ _ => Real.sqrt u
  epsilonTol_pos := fun _ u _ _ hu _ _ => Real.sqrt_pos.2 hu

theorem OrderedPhysicalWitness.zeta_zero {T : OrderedPhysicalTolerances}
    {Q : PhysicalSequence alpha} (W : OrderedPhysicalWitness T Q) :
    Tendsto (fun j => (Q.parameters j).zeta) atTop (𝓝 0) :=
  squeeze_zero (fun j => (Q.model j).positive.zeta_pos.le)
    (fun j => (W.current_scale_bounds j).2.2.1.le) physicalSequenceScale_zero

theorem OrderedPhysicalWitness.receiver_bare_energy (hk : 0 < k)
    {Q : PhysicalSequence alpha}
    (W : OrderedPhysicalWitness (sourceReceiverPhysicalTolerances hk alpha) Q) (j : ℕ) :
    (Q.parameters j).u*matchedEnergy (receiverSharpTrial hk (W.fullSigns j))
      (receiverSharpTrial hk (W.fullSigns j)) < 1 := by
  have heta : (Q.parameters j).eta < receiverBareEnergyRadius hk alpha (Q.parameters j).u :=
    (W.bounds j).eta_tol
  have hzeta : (Q.parameters j).zeta <
      (Q.parameters j).eta*receiverBareEnergyRadius hk alpha (Q.parameters j).u :=
    (W.bounds j).zeta_tol
  have hratio : (Q.parameters j).zeta/(Q.parameters j).eta <
      receiverBareEnergyRadius hk alpha (Q.parameters j).u :=
    (div_lt_iff₀ (Q.model j).positive.eta_pos).mpr (by simpa only [mul_comm] using hzeta)
  exact receiverBareEnergyRadius_spec hk alpha (Q.parameters j).u
    (Q.model j).positive.u_pos (Q.model j).positive.u_lt (Q.parameters j) rfl
    (Q.model j).positive (W.fullSigns j) heta hratio

def receiverSharpTrialState (hk : 0 < k) (alpha : ℝ) (p : Parameters) : PlanarState k alpha :=
  receiverVertexState hk alpha (fun v => receiverSharpVertexValue p (receiverInnerLabel v))

def receiverSharpLimitingState (hk : 0 < k) (alpha : ℝ) : PlanarState k alpha :=
  receiverVertexState hk alpha ![0,0,0,-(1/3)]

theorem PhysicalSequence.receiverChild_coordinate_tendsto (Q : PhysicalSequence alpha)
    {T : OrderedPhysicalTolerances} (W : OrderedPhysicalWitness T Q)
    (i : Fin 4) (a : Fin 2) :
    Tendsto (fun j => ofPoint (receiverChild (Q.parameters j).u
      (Q.parameters j).eta (Q.parameters j).zeta i) a) atTop
      (𝓝 (ofPoint (parent 0 i) a)) := by
  have hc : Continuous (fun t : ℝ × (ℝ × ℝ) =>
      ofPoint (receiverChild t.1 t.2.1 t.2.2 i) a) := by
    fin_cases i <;> fin_cases a <;>
      norm_num [ofPoint,receiverChild,receiverCentroid_formula,receiverUnshrunk,
        parent,s] <;> fun_prop
  have h := (hc.tendsto (0,(0,0))).comp
    (Q.u_zero.prodMk_nhds (Q.eta_zero.prodMk_nhds W.zeta_zero))
  have h0 : receiverChild 0 0 0 i = parent 0 i := by
    apply Prod.ext <;> simp [receiverChild,receiverUnshrunk]
  rw [← h0]
  exact h

theorem PhysicalSequence.receiverSharpValues_tendsto (Q : PhysicalSequence alpha)
    {T : OrderedPhysicalTolerances} (W : OrderedPhysicalWitness T Q) (v : Fin 4) :
    Tendsto (fun j => receiverSharpVertexValue (Q.parameters j) (receiverInnerLabel v))
      atTop (𝓝 (![0,0,0,-(1/3 : ℝ)] v)) := by
  have hx (i : Fin 4) := Q.receiverChild_coordinate_tendsto W i 0
  have hy (i : Fin 4) := Q.receiverChild_coordinate_tendsto W i 1
  have hleft (i : Fin 4) :=
    (Q.eta_zero.mul (((hy i).add_const 1).add Q.eta_zero)).div
      (tendsto_const_nhds.add Q.eta_zero) (by norm_num : (2 : ℝ)+0 ≠ 0)
  fin_cases v
  · simpa [receiverSharpVertexValue,receiverInnerLabel,receiverContactTrialValue,
      ofPoint,parent,s] using ((hx 0).sub_const 1).div_const 3
  · simpa [receiverSharpVertexValue,receiverInnerLabel,receiverLeftTrialValue,
      ofPoint,parent,s] using! hleft 1
  · simpa [receiverSharpVertexValue,receiverInnerLabel,receiverLeftTrialValue,
      ofPoint,parent,s] using! hleft 2
  · simpa [receiverSharpVertexValue,receiverInnerLabel,receiverContactTrialValue,
      ofPoint,parent,s,neg_div] using ((hx 3).sub_const 1).div_const 3

/-- Complete coefficient convergence of the produced trial state. Its
short block is zero before taking this limit; no singular normalization
or deletion of minimizer modes is used. -/
theorem PhysicalSequence.receiverSharpTrialState_tendsto (Q : PhysicalSequence alpha)
    (hk : 0 < k) {T : OrderedPhysicalTolerances} (W : OrderedPhysicalWitness T Q)
    (block : Fin 4) (a : Exponent 1 k) :
    Tendsto (fun j => stateCoefficient (receiverSharpTrialState hk alpha (Q.parameters j)) block a)
      atTop (𝓝 (stateCoefficient (receiverSharpLimitingState hk alpha) block a)) := by
  let row : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    ((LinearMap.proj (block,a)).comp (stateCoefficientMap k alpha)).comp
      (receiverVertexStateLinear hk alpha)
  have hvalues : Tendsto
      (fun j v => receiverSharpVertexValue (Q.parameters j) (receiverInnerLabel v))
      atTop (𝓝 (![0,0,0,-(1/3 : ℝ)] : Fin 4 → ℝ)) :=
    tendsto_pi_nhds.mpr (Q.receiverSharpValues_tendsto W)
  have h := (row.continuous_of_finiteDimensional.tendsto ![0,0,0,-(1/3)]).comp hvalues
  exact h

/-- Actual finite matrix convergence with two moving complete inputs.
No positive-definite cap or receiver-state compactness is assumed. -/
theorem stateAction_converging_diagonal
    (A : ℕ → RealAction (PlanarState k alpha)) (P : RealAction (PlanarState k alpha))
    (hA : ∀ x y, Tendsto (fun j => A j x y) atTop (𝓝 (P x y)))
    (x : ℕ → PlanarState k alpha) (z : PlanarState k alpha)
    (hx : ∀ block a, Tendsto (fun j => stateCoefficient (x j) block a)
      atTop (𝓝 (stateCoefficient z block a))) :
    Tendsto (fun j => A j (x j) (x j)) atTop (𝓝 (P z z)) := by
  have he : (fun j => A j (x j) (x j))=fun j =>
      ∑ a : StateCoefficientIndex k, ∑ b : StateCoefficientIndex k,
        stateCoefficient (x j) a.1 a.2*stateCoefficient (x j) b.1 b.2*
          A j (stateCoefficientGenerator k alpha a) (stateCoefficientGenerator k alpha b) := by
    funext j
    exact stateAction_expand _ _ _
  rw [he,stateAction_expand P z z]
  apply tendsto_finsetSum
  intro a ha
  apply tendsto_finsetSum
  intro b hb
  exact ((hx a.1 a.2).mul (hx b.1 b.2)).mul
    (hA (stateCoefficientGenerator k alpha a) (stateCoefficientGenerator k alpha b))

namespace PhysicalLimit
variable {hk : 0 < k} (L : PhysicalLimit (alpha := alpha) hk)

theorem receiver_sharp_cap_storage_bound {T : OrderedPhysicalTolerances}
    (W : OrderedPhysicalWitness T L.sequence) :
    ∃ B : ℝ, 0 < B ∧ ∀ j,
      (L.sequence.model j).normalizedCap hk
        (receiverSharpTrialState hk alpha (L.sequence.parameters j))
        (receiverSharpTrialState hk alpha (L.sequence.parameters j)) ≤ B := by
  have h := stateAction_converging_diagonal
    (fun j => (L.sequence.model j).normalizedCap hk) L.value.P L.cap_converges
    (fun j => receiverSharpTrialState hk alpha (L.sequence.parameters j))
    (receiverSharpLimitingState hk alpha)
    (L.sequence.receiverSharpTrialState_tendsto hk W)
  obtain ⟨B,hB,hbound⟩ := realSequence_abs_bound_of_tendsto _ _ h
  exact ⟨B,hB,fun j => (le_abs_self _).trans (hbound j)⟩

/-- The SAME actual source receiver has one u*E+P bound at every index.
Its bare cost was paid before selection; its actual cap load is bounded
from full coefficient convergence and the explicitly produced trial state. -/
theorem sourceReceiver_uniform_normalized_energy
    (W : OrderedPhysicalWitness (sourceReceiverPhysicalTolerances hk alpha) L.sequence) :
    ∃ C : ℝ, 0 < C ∧ ∀ j,
      (L.sequence.parameters j).u*matchedEnergy
          ((L.sequence.model j).receiverRestriction k
            ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
          ((L.sequence.model j).receiverRestriction k
            ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))+
        (L.sequence.model j).normalizedCap hk
          ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j))
          ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)) ≤ C := by
  obtain ⟨B,hB,hcap⟩ := L.receiver_sharp_cap_storage_bound W
  refine ⟨1+B,by linarith,?_⟩
  intro j
  have hupper := (L.sequence.model j).sourceReceiver_sharp_normalized_upper hk (W.fullSigns j)
  have hbare := W.receiver_bare_energy hk j
  have hb := hcap j
  change (L.sequence.model j).normalizedCap hk
    (receiverVertexState hk alpha
      (fun v => receiverSharpVertexValue (L.sequence.parameters j) (receiverInnerLabel v)))
    (receiverVertexState hk alpha
      (fun v => receiverSharpVertexValue (L.sequence.parameters j) (receiverInnerLabel v))) ≤ B at hb
  linarith

end PhysicalLimit

end RitzPk.Completion.Planar
