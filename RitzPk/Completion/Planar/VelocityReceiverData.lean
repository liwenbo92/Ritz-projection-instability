import RitzPk.Completion.Planar.VelocityTrialExtension
import RitzPk.Completion.Planar.VelocityTrialInput
import RitzPk.Completion.Planar.ReceiverAmplitude

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem velocityReceiverBoundary_owner_mem
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) {z : E 2}
    (hz : z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))) :
    z ∈ frameTriangle alpha p (retainedFrameIndex (receiverBoundaryOwner e)) := by
  rw [← receiverInterpolationIndex_frame_hull hsg]
  exact convexHull_mono (receiverBoundaryFace_subset_retained_owner hsg e) hz

def velocityReceiverData (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (z : E 2) : ℝ :=
  if h : ∃ e : Fin 4, z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))
  then (velocityRetainedPolynomial hk strip hp x v c (receiverBoundaryOwner h.choose)).val z
  else receiverTrialCommonValue x

theorem velocityTrialData_boundary (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) :
    EqOn (velocityTrialData hk strip hp x v c)
      (velocityRetainedPolynomial hk strip hp x v c (receiverBoundaryOwner e)).val
      (convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))) := by
  intro z hz
  exact velocityTrialData_retained hk strip hp he hsg x v c (receiverBoundaryOwner e)
    (velocityReceiverBoundary_owner_mem hsg e hz)

theorem velocityReceiverData_boundary (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) :
    EqOn (velocityReceiverData hk strip hp x v c)
      (velocityRetainedPolynomial hk strip hp x v c (receiverBoundaryOwner e)).val
      (convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))) := by
  intro z hz
  unfold velocityReceiverData
  split_ifs with h
  · exact velocityRetainedPolynomial_matches hk strip hp he hsg x v c
      (receiverBoundaryOwner h.choose) (receiverBoundaryOwner e) z
      (velocityReceiverBoundary_owner_mem hsg h.choose h.choose_spec)
      (velocityReceiverBoundary_owner_mem hsg e hz)
  · exact (h ⟨e,hz⟩).elim

/-- Whole-cell equality is proved using the original closed-cell
intersection theorem. Endpoint agreement alone would not suffice. -/
theorem velocityReceiverData_eq_trial_on_receiver (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (j : Fin 8) :
    EqOn (velocityReceiverData hk strip hp x v c) (velocityTrialData hk strip hp x v c)
      (frameTriangle alpha p (receiverFrameIndex j)) := by
  intro z hz
  unfold velocityReceiverData
  split_ifs with h
  · exact (velocityTrialData_boundary hk strip hp he hsg x v c h.choose h.choose_spec).symm
  · unfold velocityTrialData
    split_ifs with hret
    · obtain ⟨e,hsub⟩ := retained_receiver_pair_face hret.choose j
      have hcommon : z ∈ convexHull ℝ
          (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
            ((retainedFullLabels hret.choose ∩
              fullLabels (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex j)) :
                Finset (Fin 14)) : Set (Fin 14))) := by
        unfold retainedFullLabels
        rw [← frameTriangles_hull_inter hsg (retainedFrameIndex hret.choose) (receiverFrameIndex j)]
        exact ⟨hret.choose_spec,hz⟩
      apply (h ⟨e,?_⟩).elim
      rw [receiverBoundaryFace_coe]
      exact convexHull_mono (Set.image_mono hsub) hcommon
    · rfl

def velocityReceiverInterpolant (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    matchedLocalPk
      (fun _ : simplicialTopCells (receiverInterpolationComplex alpha p hsg) => k)
      (simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)) :=
  globalPkInterpolant (k := k) (receiverInterpolationComplex alpha p hsg)
    (receiverInterpolationVertices alpha p) (velocityReceiverData hk strip hp x v c)

private theorem interpolant_congr_on_cell {d : ℕ} (hk : 0 < k)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (V : Finset (E d))
    (hV : ∀ s : simplicialTopCells R, (s.val : Set (E d)) ⊆ V)
    (s : simplicialTopCells R) (u v : E d → ℝ)
    (hu : EqOn u v (simplicialTopCellHull R s)) :
    (globalPkInterpolant (k := k) R V u).val s = (globalPkInterpolant (k := k) R V v).val s := by
  apply latticeEval_injective (cellBasis R s) hk
  funext a
  change (globalCellInterpolant (k := k) R V s u).val (latticeNode (cellBasis R s) a) =
    (globalCellInterpolant (k := k) R V s v).val (latticeNode (cellBasis R s) a)
  rw [globalCellInterpolant_node R V hV hk,globalCellInterpolant_node R V hV hk]
  apply hu
  change _ ∈ convexHull ℝ (s.val : Set (E d))
  rw [← range_physicalTopCellBasis R s]
  exact latticeNode_mem (cellBasis R s) hk a

/-- Equality of the complete original receiver polynomial with the
boundary-only interpolant. This is not a new recovery-field choice. -/
theorem velocityTrialFrame_receiver_polynomial (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (i : Fin 8) :
    (velocityTrialFrame hk strip hp hsg x v c).val (receiverFrameIndex i)=
      (velocityReceiverInterpolant hk strip hp hsg x v c).val
        (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))) := by
  apply interpolant_congr_on_cell hk (receiverInterpolationComplex alpha p hsg)
    (receiverInterpolationVertices alpha p) (receiverInterpolationVertices_cover hsg)
    (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)))
    (velocityTrialData hk strip hp x v c) (velocityReceiverData hk strip hp x v c)
  rw [receiverInterpolationIndex_frame_hull]
  exact (velocityReceiverData_eq_trial_on_receiver hk strip hp he hsg x v c i).symm

end RitzPk.Completion.Planar
