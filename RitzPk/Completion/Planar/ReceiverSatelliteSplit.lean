import RitzPk.Completion.Planar.ReceiverCornerSplit
import RitzPk.Completion.Planar.PhysicalAggregateFinite
import RitzPk.Completion.Planar.ReceiverSourceSolve

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- A full common constant is the actual loaded receiver minimizer for
its constant exterior data, for every PSD child action. -/
theorem receiverFibreProjection_constant (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
    (c : ℝ) :
    receiverFibreProjection hk hsg A hA
      (constantMatched (fun _ : Fin 8 => k)
        (fun i => frameTriangle alpha p (receiverFrameIndex i)) c)=
      constantMatched (fun _ : Fin 8 => k)
        (fun i => frameTriangle alpha p (receiverFrameIndex i)) c := by
  let U : ReceiverFields k alpha p := constantMatched _ _ c
  have hbare : matchedEnergy U U=0 :=
    (matchedEnergy_kernel_constants (receiverCell_compact hsg)
      (receiverCell_interior_nonempty hsg) (receiverCells_connected hsg) U).mpr
      ⟨c,by intro i x; rfl⟩
  have hzero : receiverLoadedAction hk hsg A U U=0 := by
    rw [receiverLoadedAction_apply,hbare]
    change 0+A (receiverInnerState hk hsg (constantMatched _ _ c))
      (receiverInnerState hk hsg (constantMatched _ _ c))=0
    rw [receiverInnerState_constant,map_zero,zero_add]
  apply (receiverFibreProjection_unique hk hsg A hAs hA U U ?_).symm
  refine ⟨rfl,?_⟩
  intro V hV
  rw [hzero]
  exact receiverLoadedAction_nonnegative hk hsg A hA V

/-- Exact full-basis rank-one trace. This is used only after an actual
source column and an actual finite cut functional have been constructed. -/
theorem coefficientTrace_smulRight {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (f : Module.Dual ℝ X) (z : X) :
    coefficientTrace (f.smulRight z)=f z := by
  let b := Module.finBasis ℝ X
  rw [coefficientTrace_eq_basis_sum]
  change (∑ i, b.coord i (f (b i) • z))=f z
  simp only [map_smul,smul_eq_mul]
  calc
    _ = ∑ i, b.repr z i*f (b i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact mul_comm _ _
    _ = f (∑ i, b.repr z i • b i) := by
      simp only [map_sum,map_smul,smul_eq_mul]
    _ = f z := congrArg f (b.sum_repr z)

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- The actual full receiver solve followed by the original complete
inner quotient and short normalization. -/
def normalizedReceiverCondensation
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ReceiverFields k alpha p →ₗ[ℝ] PlanarState k alpha :=
  (shortScale p.u).comp ((receiverInnerState hk hsg).comp
    (receiverFibreProjection hk hsg (R.receiverStationaryLoad hk)
      (R.receiverStationaryLoad_nonnegative hk)))

theorem normalizedReceiverCondensation_exterior_congr
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U V : ReceiverFields k alpha p)
    (hUV : receiverExteriorTrace k alpha p U=receiverExteriorTrace k alpha p V) :
    R.normalizedReceiverCondensation hk hsg U=R.normalizedReceiverCondensation hk hsg V := by
  unfold normalizedReceiverCondensation
  simp only [LinearMap.comp_apply]
  rw [receiverFibreProjection_trace_congr hk hsg _
    (R.receiverStationaryLoad_symmetric hk) _ U V hUV]

theorem normalizedReceiverCondensation_constant
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (c : ℝ) :
    R.normalizedReceiverCondensation hk hsg
      (constantMatched (fun _ : Fin 8 => k)
        (fun i => frameTriangle alpha p (receiverFrameIndex i)) c)=0 := by
  unfold normalizedReceiverCondensation
  simp only [LinearMap.comp_apply]
  rw [receiverFibreProjection_constant hk hsg _ (R.receiverStationaryLoad_symmetric hk),
    receiverInnerState_constant,map_zero]

/-- The actual global stationary minimizer uses this very same complete
local solve. No local-minimizing-field hypothesis is added. -/
theorem normalizedSatelliteTransfer_condensed
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (x : PlanarState k alpha) :
    R.normalizedSatelliteTransfer hk x=R.normalizedReceiverCondensation hk hsg
      (R.receiverRestriction k (R.normalizedMinimizer hk x)) := by
  have he := R.receiverRestriction_lift hk hsg (R.response k hk).stationaryResponse.S
    (R.response k hk).stationaryResponse.symm (R.response k hk).stationaryResponse.psd
    (R.normalizedRoot hk x) (R.receiverRestriction k (R.normalizedMinimizer hk x)) rfl
  change R.normalizedSatelliteTransfer hk x=shortScale p.u
    (receiverInnerState hk hsg (receiverFibreProjection hk hsg
      (R.receiverStationaryLoad hk) (R.receiverStationaryLoad_nonnegative hk)
      (R.receiverRestriction k (R.normalizedMinimizer hk x))))
  unfold receiverStationaryLoad
  rw [← he,R.receiverRestriction_innerState hk hsg]
  <;> rfl

theorem normalizedReceiverCondensation_constant_mode
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    R.normalizedReceiverCondensation hk hsg
      (receiverCornerRepresentative hk hsg (receiverCornerModeValue p.eta 0))=0 := by
  let K : ReceiverFields k alpha p := constantMatched _ _ 1
  have htrace : receiverExteriorTrace k alpha p
      (receiverCornerRepresentative hk hsg (receiverCornerModeValue p.eta 0))=
        receiverExteriorTrace k alpha p K := by
    funext e
    apply lineValue_injective
    funext t
    rw [receiverCornerRepresentative_exterior,receiverExteriorTrace_value]
    change lineValue (lineEndpointAffine hk 1 1) t=1
    simp [lineEndpointAffine,lineValue,linePoint]
  rw [R.normalizedReceiverCondensation_exterior_congr hk hsg _ K htrace]
  exact R.normalizedReceiverCondensation_constant hk hsg 1

/-- The source corner mode is the original g datum. The difference
from its full physical source representative is exactly one common alpha. -/
theorem normalizedReceiverCondensation_source_mode
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    R.normalizedReceiverCondensation hk hsg
      (receiverCornerRepresentative hk hsg (receiverCornerModeValue p.eta 3))=
        p.eta⁻¹ • R.sourceReceiverState hk hsg := by
  let U := R.receiverRestriction k (R.receiverSourceTrial hk hsg)
  let K : ReceiverFields k alpha p := constantMatched _ _ alpha
  have htrace : receiverExteriorTrace k alpha p
      (receiverCornerRepresentative hk hsg (receiverCornerModeValue p.eta 3))=
        receiverExteriorTrace k alpha p (U+K) := by
    funext e
    apply lineValue_injective
    funext t
    rw [receiverCornerRepresentative_exterior,map_add]
    simp only [Pi.add_apply,lineValue_add]
    rw [R.receiverSourceTrial_exterior hk hsg,receiverExteriorTrace_value]
    change lineValue (lineEndpointAffine hk (receiverSourceCornerValue e)
        (receiverSourceCornerValue (e+1))) t=
      lineValue (lineEndpointAffine hk (receiverSourceCornerValue e-alpha)
        (receiverSourceCornerValue (e+1)-alpha)) t+alpha
    simp only [lineEndpointAffine,lineValue,linePoint]
    ring
  rw [R.normalizedReceiverCondensation_exterior_congr hk hsg _ (U+K) htrace,map_add]
  have hK : R.normalizedReceiverCondensation hk hsg K=0 :=
    R.normalizedReceiverCondensation_constant hk hsg alpha
  rw [hK,add_zero,R.sourceReceiverState_eq hk hsg,map_smul,smul_smul,
    inv_mul_cancel₀ R.positive.eta_pos.ne',one_smul]
  <;> rfl

/-- Two actual condensed responses to material X and Y exterior data.
They are not identified here with the affine map in the leading trace formula. -/
def receiverAffineBoundaryResponse
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 2) : PlanarState k alpha :=
  R.normalizedReceiverCondensation hk hsg
    (receiverCornerRepresentative hk hsg (receiverCornerModeValue p.eta ⟨i.val+1,by omega⟩))

/-- Exact full-state identity for every matched field. The remainder
retains all exterior endpoint-zero and internal modes. -/
theorem normalizedReceiverCondensation_corner_split
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) :
    R.normalizedReceiverCondensation hk hsg U=
      receiverCornerModes p.eta (receiverCornerData U) 1 • R.receiverAffineBoundaryResponse hk hsg 0+
      receiverCornerModes p.eta (receiverCornerData U) 2 • R.receiverAffineBoundaryResponse hk hsg 1+
      (receiverCornerModes p.eta (receiverCornerData U) 3/p.eta) • R.sourceReceiverState hk hsg+
      R.normalizedReceiverCondensation hk hsg (receiverCornerRemainder hk hsg U) := by
  have heta : 1+p.eta≠0 := ne_of_gt (by linarith [R.positive.eta_pos])
  have hU : U=receiverCornerRepresentative hk hsg (receiverCornerData U)+
      receiverCornerRemainder hk hsg U := by
    change U=receiverCornerRepresentative hk hsg (receiverCornerData U)+
      (U-receiverCornerRepresentative hk hsg (receiverCornerData U))
    abel
  have hmap := congrArg (R.normalizedReceiverCondensation hk hsg) hU
  rw [map_add,receiverCornerRepresentative_modes hk hsg heta,map_sum] at hmap
  simp only [map_smul,Fin.sum_univ_four] at hmap
  rw [R.normalizedReceiverCondensation_constant_mode hk hsg,
    R.normalizedReceiverCondensation_source_mode hk hsg] at hmap
  simp only [smul_zero,zero_add,smul_smul,← div_eq_mul_inv,add_assoc] at hmap
  simp only [add_assoc]
  exact hmap

def satelliteCornerModes : PlanarState k alpha →ₗ[ℝ] (Fin 4 → ℝ) :=
  (receiverCornerModes p.eta).comp (receiverCornerData.comp
    ((R.receiverRestriction k).comp (R.normalizedMinimizerLinear hk)))

/-- The two affine-boundary columns with their actual minimizing corner
coefficients. No finite-width derivative or leading affine formula is presumed. -/
def satelliteAffineBoundaryPart
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) : Module.End ℝ (PlanarState k alpha) :=
  (((LinearMap.proj 1).comp (R.satelliteCornerModes hk)).smulRight
    (R.receiverAffineBoundaryResponse hk hsg 0))+
  (((LinearMap.proj 2).comp (R.satelliteCornerModes hk)).smulRight
    (R.receiverAffineBoundaryResponse hk hsg 1))

/-- The entire actual endpoint-zero exterior remainder after its full
receiver solve. It is not assigned a smallness or boundedness status. -/
def satelliteCornerRemainder
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) : Module.End ℝ (PlanarState k alpha) :=
  (R.normalizedReceiverCondensation hk hsg).comp
    ((receiverCornerRemainder hk hsg).comp
      ((R.receiverRestriction k).comp (R.normalizedMinimizerLinear hk)))

/-- A genuine finite physical cut functional, read from the four
actual source-corner values of the full stationary minimizer. Its sign
and scale make the ensuing original trace-defect identity exact. It is
not defined by the variational row or asserted to have its error bound. -/
def finiteReceiverCutRow : Module.Dual ℝ (PlanarState k alpha) :=
  (-p.u/(p.epsilon*p.eta)) • ((LinearMap.proj 3).comp (R.satelliteCornerModes hk))

theorem finiteReceiverCutRow_corner_formula (x : PlanarState k alpha) :
    R.finiteReceiverCutRow hk x=
      (-p.u/(p.epsilon*p.eta))*
        (p.eta*receiverCornerData (R.receiverRestriction k (R.normalizedMinimizer hk x)) 2+
          (2-2*p.eta)*receiverCornerData (R.receiverRestriction k (R.normalizedMinimizer hk x)) 1+
          2*p.eta*receiverCornerData (R.receiverRestriction k (R.normalizedMinimizer hk x)) 3-
          (2+p.eta)*receiverCornerData (R.receiverRestriction k (R.normalizedMinimizer hk x)) 0)/
        (1+p.eta) := by
  let w := receiverCornerData (R.receiverRestriction k (R.normalizedMinimizer hk x))
  change (-p.u/(p.epsilon*p.eta))*((p.eta*w 2
    +(2-2*p.eta)*w 1+2*p.eta*w 3-(2+p.eta)*w 0)/(1+p.eta))=
      (-p.u/(p.epsilon*p.eta))*(p.eta*w 2
        +(2-2*p.eta)*w 1+2*p.eta*w 3-(2+p.eta)*w 0)/(1+p.eta)
  ring

/-- Exact all-mode factorization of the actual satellite transfer. The
rank-one column is the SAME sourceReceiverState used by the energy and
observation producers; the complete remaining polynomial map is explicit. -/
theorem normalizedSatelliteTransfer_source_split
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    R.normalizedSatelliteTransfer hk=R.satelliteAffineBoundaryPart hk hsg+
      ((-(p.epsilon/p.u)) • ((R.finiteReceiverCutRow hk).smulRight (R.sourceReceiverState hk hsg)) :
        Module.End ℝ (PlanarState k alpha))+
      R.satelliteCornerRemainder hk hsg := by
  apply LinearMap.ext
  intro x
  rw [R.normalizedSatelliteTransfer_condensed hk hsg,
    R.normalizedReceiverCondensation_corner_split hk hsg]
  have hscale : -(p.epsilon/p.u)*(-p.u/(p.epsilon*p.eta))=p.eta⁻¹ := by
    field_simp [R.positive.epsilon_pos.ne',R.positive.u_pos.ne',R.positive.eta_pos.ne']
    <;> ring
  change _=R.satelliteAffineBoundaryPart hk hsg x+(-(p.epsilon/p.u)) •
    (((-p.u/(p.epsilon*p.eta))*R.satelliteCornerModes hk x 3) • R.sourceReceiverState hk hsg)+
      R.satelliteCornerRemainder hk hsg x
  rw [smul_smul]
  rw [show -(p.epsilon/p.u)*
      ((-p.u/(p.epsilon*p.eta))*R.satelliteCornerModes hk x 3)=
        R.satelliteCornerModes hk x 3/p.eta by rw [← mul_assoc,hscale]; ring]
  <;> rfl

theorem physicalTraceDefect_source_split
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    physicalTraceDefect R hk=
      -coefficientTrace (X := PlanarState k alpha) (R.normalizedMinimizerVelocityLinear hk)-
        (endpointSign k/p.epsilon)*coefficientTrace (X := PlanarState k alpha) (R.satelliteAffineBoundaryPart hk hsg)+
        (endpointSign k/p.u)*R.finiteReceiverCutRow hk (R.sourceReceiverState hk hsg)-
        (endpointSign k/p.epsilon)*coefficientTrace (X := PlanarState k alpha) (R.satelliteCornerRemainder hk hsg) := by
  rw [R.physicalTraceDefect_two_child hk,R.normalizedSatelliteTransfer_source_split hk hsg]
  simp only [sub_eq_add_neg,coefficientTrace_add,coefficientTrace_neg,
    coefficientTrace_smul,coefficientTrace_smulRight]
  field_simp [R.positive.epsilon_pos.ne',R.positive.u_pos.ne']
  <;> ring

end PhysicalModel
end RitzPk.Completion.Planar
