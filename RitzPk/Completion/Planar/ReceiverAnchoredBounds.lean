import RitzPk.Completion.Planar.ReceiverAffineStates
import RitzPk.Completion.Planar.ReceiverSourceSolve

/-!
# Actual whole-edge receiver errors at fixed positive geometry

The original exterior-zero receiver Hessian controls the complete
coefficient square of all four anchored inner polynomials. This is a
finite-dimensional estimate on the actual eight physical cells; it
retains every coefficient and uses the produced exterior-zero kernel.

Applied to the genuine stationary-loaded source receiver and the improved
affine competitor, exact variational Pythagoras bounds the full error
energy by the competitor's loaded energy. The whole-edge bound below is
therefore an actual minimizing-field consequence, not an edge-convergence
premise. Its coercivity constant is allowed to depend on ALL geometry
parameters. To obtain vanishing characteristic/contact errors, the
separate stretched directional estimates must control that dependence;
this fixed-geometry theorem alone does not supply their small factors.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

private theorem anchoredKernelBound {H X : Type*}
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [AddCommGroup X] [Module ℝ X]
    (a : RealAction H) (R : H →ₗ[ℝ] X)
    (ha : actionSymmetric a) (hR : kernelPositive a R)
    (L : Fin 4 → H →ₗ[ℝ] totalDegreeSpace 1 k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U : H, R U=0 →
      (∑ e : Fin 4, coefficientSq (L e U)) ≤ C*a U U := by
  let B : RealAction (LinearMap.ker R) :=
    ∑ e : Fin 4, pullAction (trialLineCoefficientAction k) ((L e).comp (LinearMap.ker R).subtype)
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (kernelAction a R) B
    (fun x y => ha x.val y.val) hR
  refine ⟨C,hC,?_⟩
  intro U hU
  have h := hbound (⟨U,hU⟩ : LinearMap.ker R)
  simpa only [B,kernelAction,pullAction_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,Submodule.subtype_apply,trialLineCoefficientAction_diagonal] using h

/-- One fixed positive geometry, one constant, all complete zero-outer
fields and all four complete inner edge polynomials simultaneously. -/
theorem receiverInnerAnchoredEdge_kernel_bound
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U : ReceiverFields k alpha p,
      receiverExteriorTrace k alpha p U=0 →
      (∑ e : Fin 4, coefficientSq (receiverInnerAnchoredEdge k alpha p e U)) ≤
        C*matchedEnergy U U := by
  exact anchoredKernelBound (matchedEnergyAction (degree := fun _ : Fin 8 => k)
      (receiverCell_compact hsg)) (receiverExteriorTrace k alpha p)
    (matchedEnergyAction_symm _) (receiverBare_kernel_positive hsg)
    (receiverInnerAnchoredEdge k alpha p)

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- The same actual normalized receiver can be compared with the
improved eight-cell trial, independently of the representative used
earlier to solve its complete exterior fibre. -/
theorem sourceReceiver_sharp_trial_upper
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    p.u*matchedEnergy (R.receiverRestriction k (R.sourceReceiverField hk hsg))
        (R.receiverRestriction k (R.sourceReceiverField hk hsg))+
      R.normalizedCap hk (R.sourceReceiverState hk hsg) (R.sourceReceiverState hk hsg) ≤
      p.u*receiverLoadedAction hk hsg (R.receiverStationaryLoad hk)
        (receiverSharpTrial hk hsg) (receiverSharpTrial hk hsg) := by
  have h := (receiverFibreProjection_minimizes hk hsg (R.receiverStationaryLoad hk)
    (R.receiverStationaryLoad_symmetric hk) (R.receiverStationaryLoad_nonnegative hk)
    (p.eta • R.receiverRestriction k (R.receiverSourceTrial hk hsg))).2
      (receiverSharpTrial hk hsg) (R.receiverSharpTrial_same_source_fibre hk hsg)
  have hu := mul_le_mul_of_nonneg_left h R.positive.u_pos.le
  rw [← R.sourceReceiverField_projection hk hsg,
    R.receiverStationaryLoad_normalized_energy hk hsg] at hu
  exact hu

/-- Full-state normalization of the actual stationary receiver load. -/
theorem receiverStationaryLoad_scaled (x y : PlanarState k alpha) :
    p.u*R.receiverStationaryLoad hk x y=
      R.normalizedCap hk (shortScale p.u x) (shortScale p.u y) := by
  rw [R.normalizedCap_apply]
  change p.u*(R.response k hk).stationaryResponse.S
      ((physicalCoordinates R hk).equiv.symm x)
      ((physicalCoordinates R hk).equiv.symm y)=
    p.u*(R.response k hk).stationaryResponse.S
      ((physicalCoordinates R hk).equiv.symm (shortScaleInv p.u (shortScale p.u x)))
      ((physicalCoordinates R hk).equiv.symm (shortScaleInv p.u (shortScale p.u y)))
  rw [(shortScale_inverse p.u R.positive.u_pos x).2,
    (shortScale_inverse p.u R.positive.u_pos y).2]

/-- The sharp trial's child load is evaluated on its explicit full
state. The short normalization contributes no singular factor because
the complete H block of this particular trial is exactly zero. -/
theorem sourceReceiver_sharp_normalized_upper
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    p.u*matchedEnergy (R.receiverRestriction k (R.sourceReceiverField hk hsg))
        (R.receiverRestriction k (R.sourceReceiverField hk hsg))+
      R.normalizedCap hk (R.sourceReceiverState hk hsg) (R.sourceReceiverState hk hsg) ≤
      p.u*matchedEnergy (receiverSharpTrial hk hsg) (receiverSharpTrial hk hsg)+
        R.normalizedCap hk
          (receiverVertexState hk alpha
            (fun v => receiverSharpVertexValue p (receiverInnerLabel v)))
          (receiverVertexState hk alpha
            (fun v => receiverSharpVertexValue p (receiverInnerLabel v))) := by
  have h := R.sourceReceiver_sharp_trial_upper hk hsg
  rw [receiverLoadedAction_apply,mul_add,R.receiverStationaryLoad_scaled,
    receiverSharpTrial_shortScale,receiverSharpTrial_innerState] at h
  exact h

theorem sourceReceiver_error_exterior_zero
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverExteriorTrace k alpha p
      (receiverSharpTrial hk hsg-R.receiverRestriction k (R.sourceReceiverField hk hsg))=0 := by
  rw [map_sub (receiverExteriorTrace k alpha p) (receiverSharpTrial hk hsg) _,
    R.receiverSharpTrial_same_source_fibre hk hsg,
    R.sourceReceiverField_projection hk hsg,receiverFibreProjection_trace,sub_self]

/-- This is a true minimizing-field error estimate. The load is the
actual stationary cap and the field is the produced complete receiver.
Its proof uses the exact energy gap, not response closeness. -/
theorem sourceReceiver_error_energy_le_sharp_trial
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    matchedEnergy
        (receiverSharpTrial hk hsg-R.receiverRestriction k (R.sourceReceiverField hk hsg))
        (receiverSharpTrial hk hsg-R.receiverRestriction k (R.sourceReceiverField hk hsg)) ≤
      receiverLoadedAction hk hsg (R.receiverStationaryLoad hk)
        (receiverSharpTrial hk hsg) (receiverSharpTrial hk hsg) := by
  let U := p.eta • R.receiverRestriction k (R.receiverSourceTrial hk hsg)
  let W := receiverSharpTrial hk hsg-R.receiverRestriction k (R.sourceReceiverField hk hsg)
  have hgap := receiverCondensedAction_pythagoras hk hsg (R.receiverStationaryLoad hk)
    (R.receiverStationaryLoad_symmetric hk) (R.receiverStationaryLoad_nonnegative hk)
    U (receiverSharpTrial hk hsg) (R.receiverSharpTrial_same_source_fibre hk hsg)
  have hcond : 0 ≤ receiverCondensedAction hk hsg (R.receiverStationaryLoad hk)
      (R.receiverStationaryLoad_nonnegative hk) U U :=
    receiverLoadedAction_nonnegative hk hsg (R.receiverStationaryLoad hk)
      (R.receiverStationaryLoad_nonnegative hk) _
  rw [← R.sourceReceiverField_projection hk hsg] at hgap
  have hload : 0 ≤ R.receiverStationaryLoad hk
      (receiverInnerState hk hsg W) (receiverInnerState hk hsg W) :=
    R.receiverStationaryLoad_nonnegative hk _
  change matchedEnergy W W ≤ _
  change _=receiverCondensedAction hk hsg (R.receiverStationaryLoad hk)
    (R.receiverStationaryLoad_nonnegative hk) U U+
      (matchedEnergy W W+R.receiverStationaryLoad hk
        (receiverInnerState hk hsg W) (receiverInnerState hk hsg W)) at hgap
  linarith

/-- Actual complete characteristic/contact errors are bounded in one
fixed geometry. The full polynomial coefficient sum appears explicitly;
no sampling or deletion of the q,c,H modes occurs. The constant has no
asserted uniformity as eta or zeta tend to zero. -/
theorem sourceReceiver_whole_edge_error_bound
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∑ e : Fin 4, coefficientSq
        (receiverInnerAnchoredEdge k alpha p e
          (receiverSharpTrial hk hsg-R.receiverRestriction k (R.sourceReceiverField hk hsg)))) ≤
        C*receiverLoadedAction hk hsg (R.receiverStationaryLoad hk)
          (receiverSharpTrial hk hsg) (receiverSharpTrial hk hsg) := by
  obtain ⟨C,hC,hbound⟩ := receiverInnerAnchoredEdge_kernel_bound (k := k) hsg
  refine ⟨C,hC,?_⟩
  exact (hbound _ (R.sourceReceiver_error_exterior_zero hk hsg)).trans
    (mul_le_mul_of_nonneg_left (R.sourceReceiver_error_energy_le_sharp_trial hk hsg)
      (le_trans zero_le_one hC))

end PhysicalModel
end RitzPk.Completion.Planar
