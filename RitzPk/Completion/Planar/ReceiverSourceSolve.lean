import RitzPk.Completion.Planar.ReceiverSourceDatum
import RitzPk.Completion.Planar.ReceiverReplacement
import RitzPk.Completion.Planar.StationaryEnergyCancellation

/-!
# The actual stationary-loaded receiver for the retained source datum

The input is the literal full-frame affine representative produced in
ReceiverSourceDatum. The full receiver kernel equation is solved with
the ACTUAL stationary cap load and the result is glued back into the
original eighteen-cell physical gauge. This constructs the finite source
receiver, including all degree-k unknowns, on every admitted positive
member. Its full exterior trace and its complete normalized child state
are identified with the original physical maps.

An exact variational energy comparison is proved against the produced
zero-child affine field. Its right side still depends on the physical
parameters; it is not asserted to be bounded in the singular limits.
The dedicated eight-cell affine trial and both physical edge estimates
remain necessary for the original RowAsymptotics producer.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def receiverStationaryLoad : RealAction (PlanarState k alpha) :=
  R.receiverCoordinateAction hk (R.response k hk).stationaryResponse.S

theorem receiverStationaryLoad_symmetric : actionSymmetric (R.receiverStationaryLoad hk) :=
  fun x y => (R.response k hk).stationaryResponse.symm
    ((physicalCoordinates R hk).equiv.symm x) ((physicalCoordinates R hk).equiv.symm y)

theorem receiverStationaryLoad_nonnegative : actionPSD (R.receiverStationaryLoad hk) :=
  fun x => (R.response k hk).stationaryResponse.psd ((physicalCoordinates R hk).equiv.symm x)

/-- A finite solve on every complete exterior-zero receiver variable.
The source datum is constructed, not supplied as a new producer premise. -/
def receiverSourceSolution
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) : ReceiverFields k alpha p :=
  receiverFibreProjection hk hsg (R.receiverStationaryLoad hk)
    (R.receiverStationaryLoad_nonnegative hk)
    (R.receiverRestriction k (R.receiverSourceTrial hk hsg))

theorem receiverSourceSolution_trace
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverExteriorTrace k alpha p (R.receiverSourceSolution hk hsg)=
      receiverExteriorTrace k alpha p (R.receiverRestriction k (R.receiverSourceTrial hk hsg)) :=
  receiverFibreProjection_trace hk hsg _ _ _

theorem receiverSourceSolution_exterior
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) :
    receiverExteriorTrace k alpha p (R.receiverSourceSolution hk hsg) e=
      lineEndpointAffine hk (receiverSourceCornerValue e-alpha)
        (receiverSourceCornerValue (e+1)-alpha) := by
  rw [R.receiverSourceSolution_trace hk hsg,R.receiverSourceTrial_exterior hk hsg]

theorem receiverSourceSolution_minimizes
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    minimizesFibre (receiverLoadedAction hk hsg (R.receiverStationaryLoad hk))
      (receiverExteriorTrace k alpha p)
      (receiverExteriorTrace k alpha p (R.receiverRestriction k (R.receiverSourceTrial hk hsg)))
      (R.receiverSourceSolution hk hsg) :=
  receiverFibreProjection_minimizes hk hsg _ (R.receiverStationaryLoad_symmetric hk)
    (R.receiverStationaryLoad_nonnegative hk) _

/-- The selected receiver is a genuine complete physical field. The
retained ten polynomials are the actual source representative, and the
receiver replacement preserves their full exterior trace and root gauge. -/
def receiverSourceFullSolution
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    R.geometry.Gauge R.traceGeometry k :=
  R.receiverReplacement hsg (R.receiverSourceTrial hk hsg)
    (R.receiverSourceSolution hk hsg) (R.receiverSourceSolution_trace hk hsg)

theorem receiverSourceFullSolution_restriction
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    R.receiverRestriction k (R.receiverSourceFullSolution hk hsg)=
      R.receiverSourceSolution hk hsg :=
  R.receiverRestriction_replacement hsg _ _ _

/-- Exactly the eta rescaling of the physical source receiver. The
single common root constant is already fixed by the physical gauge. -/
def sourceReceiverField
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    R.geometry.Gauge R.traceGeometry k := p.eta • R.receiverSourceFullSolution hk hsg

def sourceReceiverState
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) : PlanarState k alpha :=
  R.normalizedReceiverTrace hk (R.sourceReceiverField hk hsg)

theorem sourceReceiverField_projection
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    R.receiverRestriction k (R.sourceReceiverField hk hsg)=
      receiverFibreProjection hk hsg (R.receiverStationaryLoad hk)
        (R.receiverStationaryLoad_nonnegative hk)
        (p.eta • R.receiverRestriction k (R.receiverSourceTrial hk hsg)) := by
  change R.receiverRestriction k (p.eta • R.receiverSourceFullSolution hk hsg)=_
  rw [map_smul,map_smul,R.receiverSourceFullSolution_restriction hk hsg]
  rfl

theorem sourceReceiverState_eq
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    R.sourceReceiverState hk hsg=
      shortScale p.u (p.eta • receiverInnerState hk hsg (R.receiverSourceSolution hk hsg)) := by
  change shortScale p.u ((physicalCoordinates R hk).equiv
    ((R.response k hk).child (R.childIndex 1)
      (p.eta • R.receiverSourceFullSolution hk hsg)))=_
  rw [map_smul,map_smul,← R.receiverRestriction_innerState hk hsg,
    R.receiverSourceFullSolution_restriction hk hsg]

/-- The exact normalization converts the actual receiver loaded action
to the original u-energy plus normalized child-cap expression. -/
theorem receiverStationaryLoad_normalized_energy
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) :
    p.u*receiverLoadedAction hk hsg (R.receiverStationaryLoad hk)
        (R.receiverRestriction k U) (R.receiverRestriction k U)=
      p.u*matchedEnergy (R.receiverRestriction k U) (R.receiverRestriction k U)+
        R.normalizedCap hk (R.normalizedReceiverTrace hk U) (R.normalizedReceiverTrace hk U) := by
  rw [receiverLoadedAction_apply,R.receiverRestriction_innerState hk hsg]
  simp only [receiverStationaryLoad,receiverCoordinateAction,pullAction_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [R.normalizedCap_apply]
  simp only [normalizedReceiverTrace,R.normalizedRoot_normalizedTrace]
  ring

/-- A produced finite trial gives a bound independent of the size of
the stationary child load, because its whole inner trace class is zero.
The bound is not uniform over u, eta or zeta. -/
theorem receiverSourceSolution_energy_upper
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverLoadedAction hk hsg (R.receiverStationaryLoad hk)
        (R.receiverSourceSolution hk hsg) (R.receiverSourceSolution hk hsg) ≤
      matchedEnergy (R.receiverRestriction k (R.receiverSourceTrial hk hsg))
        (R.receiverRestriction k (R.receiverSourceTrial hk hsg)) := by
  have h := (R.receiverSourceSolution_minimizes hk hsg).2
    (R.receiverRestriction k (R.receiverSourceTrial hk hsg)) rfl
  simpa only [receiverLoadedAction_apply,R.receiverSourceTrial_innerState hk hsg,
    map_zero,LinearMap.zero_apply,add_zero] using h

/-- The original normalized energy expression for the concrete receiver
is paid by an explicit actual trial integral. No row/energy assumption
has been inserted in the finite solve, and no singular uniformity follows
until this displayed physical right side is estimated or a sharper trial
is supplied on the same exterior fibre. -/
theorem sourceReceiver_normalized_energy_upper
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    p.u*matchedEnergy (R.receiverRestriction k (R.sourceReceiverField hk hsg))
        (R.receiverRestriction k (R.sourceReceiverField hk hsg))+
      R.normalizedCap hk (R.sourceReceiverState hk hsg) (R.sourceReceiverState hk hsg) ≤
      p.u*p.eta^2*matchedEnergy (R.receiverRestriction k (R.receiverSourceTrial hk hsg))
        (R.receiverRestriction k (R.receiverSourceTrial hk hsg)) := by
  have h := mul_le_mul_of_nonneg_left (R.receiverSourceSolution_energy_upper hk hsg)
    (mul_nonneg R.positive.u_pos.le (sq_nonneg p.eta))
  change _+R.normalizedCap hk
    (R.normalizedReceiverTrace hk (R.sourceReceiverField hk hsg))
    (R.normalizedReceiverTrace hk (R.sourceReceiverField hk hsg)) ≤ _
  rw [← R.receiverStationaryLoad_normalized_energy hk hsg]
  change p.u*receiverLoadedAction hk hsg (R.receiverStationaryLoad hk)
    (R.receiverRestriction k (p.eta • R.receiverSourceFullSolution hk hsg))
    (R.receiverRestriction k (p.eta • R.receiverSourceFullSolution hk hsg)) ≤ _
  simp only [map_smul,R.receiverSourceFullSolution_restriction hk hsg,
    LinearMap.smul_apply,smul_eq_mul]
  nlinarith only [h]

end PhysicalModel
end RitzPk.Completion.Planar
