import RitzPk.Completion.Planar.ReceiverCondensation
import RitzPk.Completion.Planar.FixedNodalEnergy

/-!
# A produced zero-child extension for every complete receiver trace

The input is an arbitrary matched field on the eight receiver cells.
Its whole exterior polynomials are prescribed as one compatible nodal
datum; that datum is zero off the four exterior edges. The actual filled
22-cell interpolation complex supplies a linear extension, whose eight
receiver cells retain the prescribed complete exterior trace and vanish
on every point of the inner child boundary.

Consequently the actual loaded receiver minimizer has an upper bound
independent of the magnitude of any PSD child load. This is a fixed
geometry statement; the later singular parameter limits are separate.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverExteriorData (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverFields k alpha p →ₗ[ℝ] (E 2 → ℝ) where
  toFun U z :=
    if h : ∃ e : Fin 4, z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))
    then (U.val (receiverInteriorEdgeOwner h.choose)).val z else 0
  map_add' U V := by
    funext z
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · exact (add_zero _).symm
  map_smul' c U := by
    funext z
    simp only [Pi.smul_apply]
    split_ifs
    · rfl
    · exact (smul_zero _).symm

theorem receiverExteriorData_boundary
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) (e : Fin 4) :
    EqOn (receiverExteriorData k alpha p U)
      (U.val (receiverInteriorEdgeOwner e)).val
      (convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))) := by
  intro z hz
  change (if h : ∃ f : Fin 4,
    z ∈ convexHull ℝ (receiverBoundaryFace alpha p f : Set (E 2))
    then (U.val (receiverInteriorEdgeOwner h.choose)).val z else 0)=_
  split_ifs with h
  · exact U.property _ _ _ (receiverExterior_owner_contains hsg h.choose z h.choose_spec)
      (receiverExterior_owner_contains hsg e z hz)
  · exact (h ⟨e,hz⟩).elim

theorem receiverExteriorData_cap
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) (j : Fin 2) :
    EqOn (receiverExteriorData k alpha p U) (fun _ => 0)
      (simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
        (receiverInterpolationIndex hsg (capIndex 1 j))) := by
  intro z hz
  change (if h : ∃ e : Fin 4,
    z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))
    then (U.val (receiverInteriorEdgeOwner h.choose)).val z else 0)=0
  split_ifs with h
  · exact (Set.disjoint_left.mp (receiverBoundaryFace_disjoint_cap hsg h.choose j)
      h.choose_spec hz).elim
  · rfl

def receiverExteriorSamples (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverFields k alpha p →ₗ[ℝ]
      (MassIndex ↥(receiverInterpolationVertices alpha p) k → ℝ) where
  toFun U a := receiverExteriorData k alpha p U
    (globalLatticeNode (receiverInterpolationVertices alpha p) a)
  map_add' U V := by funext a; exact congrFun (map_add (receiverExteriorData k alpha p) U V) _
  map_smul' c U := by funext a; exact congrFun (map_smul (receiverExteriorData k alpha p) c U) _

def receiverZeroChildInterpolant
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ReceiverFields k alpha p →ₗ[ℝ]
      matchedLocalPk
        (fun _ : simplicialTopCells (receiverInterpolationComplex alpha p hsg) => k)
        (simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)) :=
  (fixedNodalField (receiverInterpolationComplex alpha p hsg)
    (receiverInterpolationVertices alpha p) k).comp (receiverExteriorSamples k alpha p)

theorem receiverZeroChildInterpolant_eq
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) :
    receiverZeroChildInterpolant hsg U=
      globalPkInterpolant (k := k) (receiverInterpolationComplex alpha p hsg)
        (receiverInterpolationVertices alpha p) (receiverExteriorData k alpha p U) :=
  fixedNodalField_samples (receiverInterpolationComplex alpha p hsg)
    (receiverInterpolationVertices alpha p) k (receiverExteriorData k alpha p U)

def receiverZeroChildLift
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ReceiverFields k alpha p →ₗ[ℝ] ReceiverFields k alpha p where
  toFun U := ⟨fun i => (receiverZeroChildInterpolant hsg U).val
    (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))),by
      intro i j z hi hj
      apply (receiverZeroChildInterpolant hsg U).property
      · rwa [receiverInterpolationIndex_frame_hull]
      · rwa [receiverInterpolationIndex_frame_hull]⟩
  map_add' U V := by
    ext i z
    exact congrArg (fun W => (W.val
      (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)))).val z)
      (map_add (receiverZeroChildInterpolant hsg) U V)
  map_smul' c U := by
    ext i z
    exact congrArg (fun W => (W.val
      (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)))).val z)
      (map_smul (receiverZeroChildInterpolant hsg) c U)

/-- Every incident receiver cell agrees with the complete prescribed
polynomial on the full exterior edge, not merely at its endpoints. -/
theorem receiverZeroChildLift_boundary (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) (i : Fin 8) (e : Fin 4) (z : E 2)
    (hi : z ∈ frameTriangle alpha p (receiverFrameIndex i))
    (he : z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))) :
    ((receiverZeroChildLift hsg U).val i).val z=
      (U.val (receiverInteriorEdgeOwner e)).val z := by
  let owner := receiverInterpolationIndex hsg
    (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex (receiverInteriorEdgeOwner e)))
  have hsub : (receiverBoundaryFace alpha p e : Set (E 2)) ⊆ owner.val :=
    receiverBoundaryFace_subset_interior_owner hsg e
  have howner : z ∈ simplicialTopCellHull (receiverInterpolationComplex alpha p hsg) owner :=
    convexHull_mono hsub he
  have hreproduce := globalCellInterpolant_face (k := k)
    (receiverInterpolationComplex alpha p hsg) (receiverInterpolationVertices alpha p)
    (receiverInterpolationVertices_cover hsg) hk owner
    (receiverBoundaryFace alpha p e : Set (E 2)) hsub
    (receiverExteriorData k alpha p U) (U.val (receiverInteriorEdgeOwner e))
    (receiverExteriorData_boundary hsg U e) he
  have hmatch := (receiverZeroChildInterpolant hsg U).property
    (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)))
    owner z (by rwa [receiverInterpolationIndex_frame_hull]) howner
  rw [receiverZeroChildInterpolant_eq] at hmatch
  exact hmatch.trans hreproduce

theorem receiverZeroChildLift_trace (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) :
    receiverExteriorTrace k alpha p (receiverZeroChildLift hsg U)=
      receiverExteriorTrace k alpha p U := by
  funext e
  apply linePolynomial_eq_of_Icc
  intro t ht
  rw [receiverExteriorTrace_value,receiverExteriorTrace_value]
  have he := receiverSourceEdgePoint_mem_boundaryFace alpha p e t ht
  exact receiverZeroChildLift_boundary hk hsg U _ e _
    (receiverExterior_owner_contains hsg e _ he) he

theorem receiverZeroChildLift_on_cap (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) (i : Fin 8) (j : Fin 2) (z : E 2)
    (hi : z ∈ frameTriangle alpha p (receiverFrameIndex i))
    (hj : z ∈ simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
      (receiverInterpolationIndex hsg (capIndex 1 j))) :
    ((receiverZeroChildLift hsg U).val i).val z=0 := by
  let cap := receiverInterpolationIndex hsg (capIndex 1 j)
  let zeroPoly : totalDegreeSpace 2 k := 0
  have hdata : EqOn (receiverExteriorData k alpha p U) zeroPoly.val
      (convexHull ℝ (cap.val : Set (E 2))) := receiverExteriorData_cap hsg U j
  have hreproduce := globalCellInterpolant_face (k := k)
    (receiverInterpolationComplex alpha p hsg) (receiverInterpolationVertices alpha p)
    (receiverInterpolationVertices_cover hsg) hk cap (cap.val : Set (E 2))
    (fun _ h => h) (receiverExteriorData k alpha p U) zeroPoly hdata hj
  have hmatch := (receiverZeroChildInterpolant hsg U).property
    (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)))
    cap z (by rwa [receiverInterpolationIndex_frame_hull]) hj
  rw [receiverZeroChildInterpolant_eq] at hmatch
  exact hmatch.trans hreproduce

theorem receiverZeroChildLift_innerRawTrace (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) :
    receiverInnerRawTrace k alpha p (receiverZeroChildLift hsg U)=0 := by
  funext e
  apply linePolynomial_eq_of_Icc
  intro t ht
  rw [receiverInnerRawTrace_value]
  exact receiverZeroChildLift_on_cap hk hsg U _ (traceEdgeCapOwner e) _
    (receiverInner_owner_contains hsg e t ht) (trialReceiverChildPoint_mem_cap hsg e t ht)

theorem receiverZeroChildLift_innerState (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) :
    receiverInnerState hk hsg (receiverZeroChildLift hsg U)=0 := by
  have hraw := receiverZeroChildLift_innerRawTrace hk hsg U
  generalize receiverZeroChildLift hsg U = V at hraw ⊢
  have htrace : receiverInnerFullTrace hsg V=0 := by
    have hzero (e : Fin 4) : receiverInnerAnchoredEdge k alpha p e V=0 := by
      change receiverInnerRawTrace k alpha p V e-
        lineConstant k (lineValue (receiverInnerRawTrace k alpha p V 0) alpha)=0
      rw [hraw]
      exact sub_self (0 : totalDegreeSpace 1 k)
    apply fullTrace_ext
    · exact hzero 0
    · exact hzero 1
    · exact hzero 2
    · exact hzero 3
  simp only [receiverInnerState,LinearMap.comp_apply,htrace,map_zero]

/-- A uniform-in-load variational bound from a constructed field with
the same full exterior trace. No estimate on the size of A is needed. -/
theorem receiverFibreProjection_zeroChild_upper (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
    (U : ReceiverFields k alpha p) :
    receiverLoadedAction hk hsg A (receiverFibreProjection hk hsg A hA U)
        (receiverFibreProjection hk hsg A hA U) ≤
      matchedEnergy (receiverZeroChildLift hsg U) (receiverZeroChildLift hsg U) := by
  have h := (receiverFibreProjection_minimizes hk hsg A hAs hA U).2
    (receiverZeroChildLift hsg U) (receiverZeroChildLift_trace hk hsg U)
  simpa only [receiverLoadedAction_apply,receiverZeroChildLift_innerState hk hsg U,
    map_zero,LinearMap.zero_apply,add_zero] using h

end RitzPk.Completion.Planar
