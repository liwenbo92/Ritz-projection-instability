import RitzPk.Completion.Core.GeometryHarmonicReproduction
import RitzPk.Completion.Planar.ReceiverSatelliteSplit

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverAffinePolynomial (hk : 0<k) (f : E 2 →ᵃ[ℝ] ℝ) :
    totalDegreeSpace 2 k :=
  ⟨f,totalDegreeSpace_mono (by omega : 1≤k) (affineMap_mem_totalDegree_one f)⟩

theorem receiverAffinePolynomial_harmonic (hk : 0<k) (f : E 2 →ᵃ[ℝ] ℝ) :
    polynomialLaplacian (receiverAffinePolynomial hk f).val=0 :=
  affineMap_polynomialLaplacian_zero f

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0<k)

/-- Complete stationary reproduction with the actual cap, before any
planar row or expanding seed has been constructed. -/
theorem physicalStationaryLift_harmonic (P : totalDegreeSpace 2 k)
    (hP : polynomialLaplacian P.val=0) :
    (R.response k hk).lift (R.response k hk).stationaryResponse.S
      (R.response k hk).stationaryResponse.psd
      (PhysicalFrameGeometry.polynomialRoot R.geometry R.traceGeometry P)=
      PhysicalFrameGeometry.polynomialGauge R.geometry R.traceGeometry P :=
  PhysicalFrameGeometry.stationaryFrameLift_harmonic R.geometry R.traceGeometry
    hk R.capConnected (by decide : 2≤2) P hP

theorem normalizedMinimizer_harmonic (P : totalDegreeSpace 2 k)
    (hP : polynomialLaplacian P.val=0) :
    R.normalizedMinimizer hk (R.normalizedTrace hk
      (PhysicalFrameGeometry.polynomialRoot R.geometry R.traceGeometry P))=
      PhysicalFrameGeometry.polynomialGauge R.geometry R.traceGeometry P := by
  unfold normalizedMinimizer
  rw [R.normalizedRoot_normalizedTrace]
  exact R.physicalStationaryLift_harmonic hk P hP

/-- The unanchored receiver polynomial differs from the restricted
physical gauge by exactly its one common parent-anchor value. -/
theorem receiverGlobalPolynomial_split (P : totalDegreeSpace 2 k) :
    globalPolynomialMatched
      (fun i : Fin 8 => frameTriangle alpha p (receiverFrameIndex i)) P=
      R.receiverRestriction k
        (PhysicalFrameGeometry.polynomialGauge R.geometry R.traceGeometry P)+
      constantMatched (fun _ : Fin 8 => k)
        (fun i => frameTriangle alpha p (receiverFrameIndex i))
        (P.val R.traceGeometry.anchor.val) := by
  ext i z
  change P.val z=(P.val z-P.val R.traceGeometry.anchor.val)+P.val R.traceGeometry.anchor.val
  ring

/-- Genuine full-field reproduction for the actual stationary-loaded
receiver. All exterior-zero degree-k variables remain in the projection. -/
theorem receiverFibreProjection_global_harmonic
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (P : totalDegreeSpace 2 k) (hP : polynomialLaplacian P.val=0) :
    receiverFibreProjection hk hsg (R.receiverStationaryLoad hk)
      (R.receiverStationaryLoad_nonnegative hk)
      (globalPolynomialMatched
        (fun i : Fin 8 => frameTriangle alpha p (receiverFrameIndex i)) P)=
      globalPolynomialMatched
        (fun i : Fin 8 => frameTriangle alpha p (receiverFrameIndex i)) P := by
  let V := R.receiverRestriction k
    (PhysicalFrameGeometry.polynomialGauge R.geometry R.traceGeometry P)
  let K : ReceiverFields k alpha p := constantMatched _ _ (P.val R.traceGeometry.anchor.val)
  have hV : V=receiverFibreProjection hk hsg (R.receiverStationaryLoad hk)
      (R.receiverStationaryLoad_nonnegative hk) V := by
    have h := R.receiverRestriction_lift hk hsg
      (R.response k hk).stationaryResponse.S (R.response k hk).stationaryResponse.symm
      (R.response k hk).stationaryResponse.psd
      (PhysicalFrameGeometry.polynomialRoot R.geometry R.traceGeometry P) V
      (by rw [R.physicalStationaryLift_harmonic hk P hP])
    rw [R.physicalStationaryLift_harmonic hk P hP] at h
    exact h
  calc
    _ = receiverFibreProjection hk hsg (R.receiverStationaryLoad hk)
        (R.receiverStationaryLoad_nonnegative hk) (V+K) :=
      congrArg _ (R.receiverGlobalPolynomial_split P)
    _ = receiverFibreProjection hk hsg (R.receiverStationaryLoad hk)
          (R.receiverStationaryLoad_nonnegative hk) V+
        receiverFibreProjection hk hsg (R.receiverStationaryLoad hk)
          (R.receiverStationaryLoad_nonnegative hk) K := map_add _ _ _
    _ = V+K := by
      rw [← hV]
      exact congrArg (fun W => V+W)
        (receiverFibreProjection_constant hk hsg (R.receiverStationaryLoad hk)
          (R.receiverStationaryLoad_symmetric hk) (R.receiverStationaryLoad_nonnegative hk)
          (P.val R.traceGeometry.anchor.val))
    _ = _ := (R.receiverGlobalPolynomial_split P).symm

/-- The condensed harmonic state is the actual complete child trace of
the same global affine/harmonic field, with the original normalization. -/
theorem normalizedReceiverCondensation_global_harmonic
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (P : totalDegreeSpace 2 k) (hP : polynomialLaplacian P.val=0) :
    R.normalizedReceiverCondensation hk hsg
      (globalPolynomialMatched
        (fun i : Fin 8 => frameTriangle alpha p (receiverFrameIndex i)) P)=
      R.normalizedTrace hk ((R.response k hk).child (R.childIndex 1)
        (PhysicalFrameGeometry.polynomialGauge R.geometry R.traceGeometry P)) := by
  unfold normalizedReceiverCondensation
  simp only [LinearMap.comp_apply]
  rw [R.receiverFibreProjection_global_harmonic hk hsg P hP,
    R.receiverGlobalPolynomial_split,map_add,receiverInnerState_constant,add_zero,
    R.receiverRestriction_innerState hk hsg] <;> rfl

end PhysicalModel
end RitzPk.Completion.Planar
