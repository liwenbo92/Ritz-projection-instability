import RitzPk.Completion.Planar.VelocityTrialCollars

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- A whole-cell datum, retaining the complete degree-k polynomial. -/
def velocityTrialData (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (z : E 2) : ℝ :=
  if h : ∃ i : Fin 10, z ∈ frameTriangle alpha p (retainedFrameIndex i)
  then (velocityRetainedPolynomial hk strip hp x v c h.choose).val z
  else lineValue x.1.val 1

theorem velocityTrialData_retained (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (i : Fin 10) :
    EqOn (velocityTrialData hk strip hp x v c)
      (velocityRetainedPolynomial hk strip hp x v c i).val
      (frameTriangle alpha p (retainedFrameIndex i)) := by
  intro z hz
  unfold velocityTrialData
  split_ifs with h
  · exact velocityRetainedPolynomial_matches hk strip hp he hsg x v c h.choose i z h.choose_spec hz
  · exact (h ⟨i,hz⟩).elim

/-- No retained collar point lies in either receiver cap, including
vertices and lower-dimensional faces. The literal full label complex
supplies this exact disjointness. -/
theorem retainedFrame_disjoint_receiver_cap
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 10) (j : Fin 2) :
    Disjoint (frameTriangle alpha p (retainedFrameIndex i))
      (simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
        (receiverInterpolationIndex hsg (capIndex 1 j))) := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  have hi' : z ∈ simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
      (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex i))) := by
    rwa [receiverInterpolationIndex_frame_hull]
  have hcommon := (receiverInterpolationComplex alpha p hsg).convexHull_inter_convexHull
    (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex i))).property.1
    (receiverInterpolationIndex hsg (capIndex 1 j)).property.1
  have hz : z ∈ convexHull ℝ
      (((receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex i))).val : Set (E 2)) ∩
        ((receiverInterpolationIndex hsg (capIndex 1 j)).val : Set (E 2))) :=
    hcommon ▸ (show z ∈ convexHull ℝ _ ∩ convexHull ℝ _ from ⟨hi',hj⟩)
  rw [receiverInterpolationIndex_vertices,receiverInterpolationIndex_vertices,
    ← Set.image_inter (euclideanFullVertex_injective alpha p.u p.eta p.zeta p.epsilon hsg),
    ← Finset.coe_inter] at hz
  change z ∈ convexHull ℝ
    (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
      ((retainedFullLabels i ∩ fullLabels (capIndex 1 j) : Finset (Fin 14)) : Set (Fin 14))) at hz
  rw [retainedFullLabels_disjoint_receiver_cap] at hz
  simp at hz

theorem velocityTrialData_receiver_cap (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (j : Fin 2) :
    EqOn (velocityTrialData hk strip hp x v c) (fun _ => lineValue x.1.val 1)
      (simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
        (receiverInterpolationIndex hsg (capIndex 1 j))) := by
  intro z hz
  unfold velocityTrialData
  split_ifs with h
  · exact (Set.disjoint_left.mp (retainedFrame_disjoint_receiver_cap hsg h.choose j)
      h.choose_spec hz).elim
  · rfl

def velocityTrialInterpolant (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    matchedLocalPk
      (fun _ : simplicialTopCells (receiverInterpolationComplex alpha p hsg) => k)
      (simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)) :=
  globalPkInterpolant (k := k) (receiverInterpolationComplex alpha p hsg)
    (receiverInterpolationVertices alpha p) (velocityTrialData hk strip hp x v c)

private theorem reproduce_on_cell {d : ℕ} (hk : 0 < k)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (V : Finset (E d))
    (hV : ∀ s : simplicialTopCells R, (s.val : Set (E d)) ⊆ V)
    (s : simplicialTopCells R) (u : E d → ℝ) (q : totalDegreeSpace d k)
    (hu : EqOn u q.val (simplicialTopCellHull R s)) :
    (globalPkInterpolant (k := k) R V u).val s = q := by
  apply latticeEval_injective (cellBasis R s) hk
  funext a
  change (globalCellInterpolant (k := k) R V s u).val
    (latticeNode (cellBasis R s) a) = q.val (latticeNode (cellBasis R s) a)
  rw [globalCellInterpolant_node R V hV hk]
  apply hu
  change _ ∈ convexHull ℝ (s.val : Set (E d))
  rw [← range_physicalTopCellBasis R s]
  exact latticeNode_mem (cellBasis R s) hk a

/-- Equality of entire physical polynomials follows from the actual
local degree-k lattice, not merely from corner interpolation. -/
theorem velocityTrialInterpolant_retained (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (i : Fin 10) :
    (velocityTrialInterpolant hk strip hp hsg x v c).val
        (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex i)))=
      velocityRetainedPolynomial hk strip hp x v c i := by
  apply reproduce_on_cell hk (receiverInterpolationComplex alpha p hsg)
    (receiverInterpolationVertices alpha p) (receiverInterpolationVertices_cover hsg)
    (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex i)))
    (velocityTrialData hk strip hp x v c)
  rw [receiverInterpolationIndex_frame_hull]
  exact velocityTrialData_retained hk strip hp he hsg x v c i

def velocityTrialFrame (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    matchedLocalPk (fun _ : Fin 18 => k) (frameTriangle alpha p) :=
  ⟨fun i => (velocityTrialInterpolant hk strip hp hsg x v c).val
      (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex i)),by
    intro i j z hi hj
    apply (velocityTrialInterpolant hk strip hp hsg x v c).property
    · rwa [receiverInterpolationIndex_frame_hull]
    · rwa [receiverInterpolationIndex_frame_hull]⟩

@[simp] theorem velocityTrialFrame_retained (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (i : Fin 10) :
    (velocityTrialFrame hk strip hp hsg x v c).val (retainedFrameIndex i)=
      velocityRetainedPolynomial hk strip hp x v c i :=
  velocityTrialInterpolant_retained hk strip hp he hsg x v c i

theorem velocityTrialFrame_root (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (i : Fin 18) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : edgePoint p e t ∈ frameTriangle alpha p i) :
    ((velocityTrialFrame hk strip hp hsg x v c).val i).val (edgePoint p e t)=
      lineValue (physicalTrialEdgeTrace hk x e) t := by
  rw [(velocityTrialFrame hk strip hp hsg x v c).property i
    (retainedFrameIndex (trialRootOwner e)) _ hi (trialRootOwner_mem alpha p e t ht)]
  rw [velocityTrialFrame_retained hk strip hp he]
  fin_cases e <;> exact velocityPhysicalCollar_root hk strip hp x v c _ t ht

theorem velocityTrialFrame_central (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (i : Fin 18) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : centralEdgePoint alpha p e t ∈ frameTriangle alpha p i) :
    ((velocityTrialFrame hk strip hp hsg x v c).val i).val (centralEdgePoint alpha p e t)=
      lineValue (physicalTrialEdgeTrace hk (x+p.epsilon • v) e) t+p.epsilon*c := by
  rw [(velocityTrialFrame hk strip hp hsg x v c).property i
    (retainedFrameIndex (trialCentralOwner e)) _ hi (trialCentralOwner_mem alpha p e t ht)]
  rw [velocityTrialFrame_retained hk strip hp he]
  fin_cases e <;> exact velocityPhysicalCollar_central hk strip hp x v c _ t ht

theorem velocityTrialFrame_receiver_cap (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (i : Fin 18) (j : Fin 2) (z : E 2)
    (hi : z ∈ frameTriangle alpha p i)
    (hj : z ∈ simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
      (receiverInterpolationIndex hsg (capIndex 1 j))) :
    ((velocityTrialFrame hk strip hp hsg x v c).val i).val z=lineValue x.1.val 1 := by
  let R := receiverInterpolationComplex alpha p hsg
  let V := receiverInterpolationVertices alpha p
  let cap := receiverInterpolationIndex hsg (capIndex 1 j)
  let q : totalDegreeSpace 2 k := ⟨fun _ => lineValue x.1.val 1,const_mem 2 k _⟩
  have hdata : EqOn (velocityTrialData hk strip hp x v c) q.val
      (convexHull ℝ (cap.val : Set (E 2))) :=
    velocityTrialData_receiver_cap hk strip hp hsg x v c j
  have hreproduce := globalCellInterpolant_face R V (receiverInterpolationVertices_cover hsg)
    hk cap (cap.val : Set (E 2)) (fun _ h => h) (velocityTrialData hk strip hp x v c) q hdata hj
  have hmatch := (velocityTrialInterpolant hk strip hp hsg x v c).property
    (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex i)) cap z
    (by rwa [receiverInterpolationIndex_frame_hull]) hj
  exact hmatch.trans hreproduce

end RitzPk.Completion.Planar
