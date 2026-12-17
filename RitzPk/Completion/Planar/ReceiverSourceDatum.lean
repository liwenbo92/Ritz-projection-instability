import RitzPk.Completion.Planar.ReceiverRestriction

/-!
# An actual full-frame representative of the retained receiver source datum

The physical source datum is affine on each of A-N, N-C, C-B, B-A,
with values (0,1/2,1,1/2). A single assignment on the fourteen literal
vertices gives a matched piecewise affine field on the original eighteen
cells. It belongs to every full Pk space with k positive. This affine
choice is only a legal representative of the exterior datum: subsequent
receiver minimization retains every original degree-k variable.

The actual root gauge subtracts precisely alpha, since the representative
has characteristic root trace t. Thus the four whole receiver polynomials
are g-alpha, with a single common constant. No receiver estimate, limiting
edge condition, or identification with the aggregate is asserted here.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- Literal source labels C=2, B=8, N=9. All other nodal values are zero.
In particular A=6 has value zero. -/
def receiverSourceVertexValue (v : Fin 14) : ℝ :=
  if v=2 then 1 else if v=8 ∨ v=9 then 1/2 else 0

def receiverSourceNodalData (alpha : ℝ) (p : Parameters) (z : E 2) : ℝ :=
  if z=euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon 2 then 1
  else if z=euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon 8 ∨
      z=euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon 9 then 1/2 else 0

theorem receiverSourceNodalData_vertex
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (v : Fin 14) :
    receiverSourceNodalData alpha p
      (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v)=
        receiverSourceVertexValue v := by
  simp only [receiverSourceNodalData,receiverSourceVertexValue,
    (euclideanFullVertex_injective alpha p.u p.eta p.zeta p.epsilon hsg).eq_iff]

def receiverSourceCellAffine
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 18) :
    E 2 →ᵃ[ℝ] ℝ :=
  nodal (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg i)
    (receiverSourceNodalData alpha p ∘
      frameBasis alpha p.u p.eta p.zeta p.epsilon hsg i)

theorem receiverSource_frameBasis_hull
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 18) :
    convexHull ℝ (range (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg i))=
      frameTriangle alpha p i := by
  rw [← receiverInterpolationIndex_frame_hull hsg]
  symm
  exact basisTopIndex_hull
    (fullFilledBasis alpha p.u p.eta p.zeta p.epsilon hsg)
    (fullFilledBasis_inter alpha p.u p.eta p.zeta p.epsilon hsg)
    (RitzPk.PlanarGeometry.frameIndex i)

theorem receiverSourceCellAffine_matches
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (i j : Fin 18) (z : E 2)
    (hi : z ∈ frameTriangle alpha p i) (hj : z ∈ frameTriangle alpha p j) :
    receiverSourceCellAffine hsg i z=receiverSourceCellAffine hsg j z := by
  apply nodal_eq_on_shared_vertices_hull
    (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg i)
    (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg j)
    (receiverSourceNodalData alpha p)
  rw [← frameBasis_inter alpha p.u p.eta p.zeta p.epsilon hsg]
  change z ∈ convexHull ℝ (range (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg i)) ∩
    convexHull ℝ (range (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg j))
  rw [receiverSource_frameBasis_hull hsg,receiverSource_frameBasis_hull hsg]
  exact ⟨hi,hj⟩

/-- An affine trial embedded in the entire degree-k space on all
eighteen original cells, with closed-face matching proved from geometry. -/
def receiverSourceLiteralField (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    matchedLocalPk (fun _ : Fin 18 => k) (frameTriangle alpha p) :=
  ⟨fun i => ⟨receiverSourceCellAffine hsg i,
    totalDegreeSpace_mono (by omega : 1 ≤ k)
      (affineMap_mem_totalDegree_one (receiverSourceCellAffine hsg i))⟩,
    receiverSourceCellAffine_matches hsg⟩

theorem receiverSourceCellAffine_vertex
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (i : Fin 18) (v : Fin 14)
    (hv : v ∈ fullLabels (RitzPk.PlanarGeometry.frameIndex i)) :
    receiverSourceCellAffine hsg i
      (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v)=
        receiverSourceVertexValue v := by
  have hrange : euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v ∈
      range (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg i) := by
    rw [frameBasis,fullFilledBasis_range]
    exact ⟨v,hv,rfl⟩
  obtain ⟨a,ha⟩ := hrange
  rw [← ha]
  change nodal _ _ _=_
  rw [nodal_vertex,Function.comp_apply,ha,receiverSourceNodalData_vertex hsg]

def receiverSourceCornerValue : Fin 4 → ℝ := ![0,1/2,1,1/2]

theorem receiverSourceCellAffine_corner
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (e : Fin 4) :
    receiverSourceCellAffine hsg (receiverFrameIndex (receiverInteriorEdgeOwner e))
        (receiverSourceVertex alpha p e)=receiverSourceCornerValue e ∧
    receiverSourceCellAffine hsg (receiverFrameIndex (receiverInteriorEdgeOwner e))
        (receiverSourceVertex alpha p (e+1))=receiverSourceCornerValue (e+1) := by
  let idx : Fin 4 → Fin 14 := ![6,9,2,8]
  have hv (a : Fin 4) : receiverSourceVertex alpha p a=
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (idx a) := by
    fin_cases a <;> rfl
  have hw (a : Fin 4) : receiverSourceVertexValue (idx a)=receiverSourceCornerValue a := by
    fin_cases a <;> rfl
  rw [hv,hv,← hw,← hw]
  constructor <;> apply receiverSourceCellAffine_vertex <;> fin_cases e <;> decide +kernel

/-- Equality on the entire affine source edge, for every parameter t.
No endpoint-only claim is used for the degree-k receiver minimizer. -/
theorem receiverSourceCellAffine_edge
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) (t : ℝ) :
    receiverSourceCellAffine hsg (receiverFrameIndex (receiverInteriorEdgeOwner e))
      (receiverSourceEdgePoint alpha p e t)=
        (1-t)*receiverSourceCornerValue e+t*receiverSourceCornerValue (e+1) := by
  obtain ⟨hleft,hright⟩ := receiverSourceCellAffine_corner hsg e
  have hpoint : receiverSourceEdgePoint alpha p e t=
      AffineMap.lineMap (receiverSourceVertex alpha p e)
        (receiverSourceVertex alpha p (e+1)) t := by
    simp only [receiverSourceEdgePoint,AffineMap.lineMap_apply_module]
  rw [hpoint,AffineMap.apply_lineMap,hleft,hright,AffineMap.lineMap_apply_ring]

theorem receiverSourceCellAffine_characteristic
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (t : ℝ) :
    receiverSourceCellAffine hsg (retainedFrameIndex (trialRootOwner 0)) (edgePoint p 0 t)=t := by
  have hr := receiverSourceCellAffine_vertex hsg
    (retainedFrameIndex (trialRootOwner 0)) 1 (by decide)
  have hv := receiverSourceCellAffine_vertex hsg
    (retainedFrameIndex (trialRootOwner 0)) 2 (by decide)
  have hpoint : edgePoint p 0 t=
      AffineMap.lineMap (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon 1)
        (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon 2) t := by
    simp [edgePoint,edgeVertices,euclideanFullVertex,frameVertices,
      AffineMap.lineMap_apply_module,ofPoint,pairPlane]
  rw [hpoint,AffineMap.apply_lineMap,hr,hv]
  rw [show receiverSourceVertexValue 1 = 0 by rfl,show receiverSourceVertexValue 2 = 1 by rfl]
  simp [AffineMap.lineMap_apply_ring]

theorem receiverSourceCellAffine_inner_vertex
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (e : Fin 4) (a : Fin 2) :
    receiverSourceCellAffine hsg (receiverFrameIndex (receiverInnerEdgeOwner e))
      (receiverInnerVertex alpha p (edgeVertices e a))=0 := by
  let idx : Fin 14 := ⟨10+(edgeVertices e a).val,by omega⟩
  have hv : receiverInnerVertex alpha p (edgeVertices e a)=
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon idx := by
    fin_cases e <;> fin_cases a <;> rfl
  rw [hv,receiverSourceCellAffine_vertex hsg _ idx (by fin_cases e <;> fin_cases a <;> decide +kernel)]
  fin_cases e <;> fin_cases a <;> rfl

theorem receiverSourceCellAffine_inner_edge
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) (t : ℝ) :
    receiverSourceCellAffine hsg (receiverFrameIndex (receiverInnerEdgeOwner e))
      (trialReceiverChildPoint alpha p e t)=0 := by
  have hpoint : trialReceiverChildPoint alpha p e t=
      AffineMap.lineMap (receiverInnerVertex alpha p (edgeVertices e 0))
        (receiverInnerVertex alpha p (edgeVertices e 1)) t := by
    simp only [trialReceiverChildPoint,receiverInnerVertex,AffineMap.lineMap_apply_module]
  rw [hpoint,AffineMap.apply_lineMap,receiverSourceCellAffine_inner_vertex,
    receiverSourceCellAffine_inner_vertex,AffineMap.lineMap_apply_ring]
  ring

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def receiverSourceTrialField
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) : R.geometry.Fields k :=
  ⟨fun i => (receiverSourceLiteralField hk hsg).val (R.frameIndex.symm i),by
    intro i j z hi hj
    apply (receiverSourceLiteralField hk hsg).property
    · rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
      exact hi
    · rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
      exact hj⟩

theorem receiverSourceTrialField_anchor
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ((R.receiverSourceTrialField hk hsg).val
      (R.traceGeometry.rootCell R.traceGeometry.anchor)).val R.traceGeometry.anchor.val=alpha := by
  have hi := R.traceGeometry.rootIncident R.traceGeometry.anchor
  have ho := trialRootOwner_mem alpha p 0 alpha R.alpha_mem_unit
  rw [← R.frameCells_eq] at ho
  rw [R.anchor_eq] at hi ⊢
  rw [(R.receiverSourceTrialField hk hsg).property _
    (R.frameIndex (retainedFrameIndex (trialRootOwner 0))) _ hi ho]
  change receiverSourceCellAffine hsg
    (R.frameIndex.symm (R.frameIndex (retainedFrameIndex (trialRootOwner 0)))) _=alpha
  rw [R.frameIndex.symm_apply_apply,receiverSourceCellAffine_characteristic]

/-- The only modification is the physical root gauge, one constant alpha. -/
def receiverSourceTrial
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    R.geometry.Gauge R.traceGeometry k :=
  gaugeSplit (fun _ : R.geometry.Cell => k) R.geometry.cells
    (R.traceGeometry.rootCell R.traceGeometry.anchor) R.traceGeometry.anchor.val
      (R.receiverSourceTrialField hk hsg)

theorem receiverSourceTrial_cell
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 18) (z : E 2) :
    ((R.receiverSourceTrial hk hsg).val.val (R.frameIndex i)).val z=
      receiverSourceCellAffine hsg i z-alpha := by
  change ((R.receiverSourceTrialField hk hsg).val (R.frameIndex i)).val z-
    ((R.receiverSourceTrialField hk hsg).val
      (R.traceGeometry.rootCell R.traceGeometry.anchor)).val R.traceGeometry.anchor.val=_
  rw [R.receiverSourceTrialField_anchor hk hsg]
  change receiverSourceCellAffine hsg (R.frameIndex.symm (R.frameIndex i)) z-alpha=_
  rw [R.frameIndex.symm_apply_apply]

theorem receiverSourceTrial_exterior
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) :
    receiverExteriorTrace k alpha p (R.receiverRestriction k (R.receiverSourceTrial hk hsg)) e=
      lineEndpointAffine hk (receiverSourceCornerValue e-alpha)
        (receiverSourceCornerValue (e+1)-alpha) := by
  apply lineValue_injective
  funext t
  rw [receiverExteriorTrace_value]
  change ((R.receiverSourceTrial hk hsg).val.val
    (R.frameIndex (receiverFrameIndex (receiverInteriorEdgeOwner e)))).val _=_
  rw [R.receiverSourceTrial_cell hk hsg,receiverSourceCellAffine_edge]
  simp only [lineEndpointAffine,lineValue,linePoint]
  ring

theorem receiverSourceTrial_innerRawTrace
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) :
    receiverInnerRawTrace k alpha p
      (R.receiverRestriction k (R.receiverSourceTrial hk hsg)) e=lineConstant k (-alpha) := by
  apply lineValue_injective
  funext t
  rw [receiverInnerRawTrace_value]
  change ((R.receiverSourceTrial hk hsg).val.val
    (R.frameIndex (receiverFrameIndex (receiverInnerEdgeOwner e)))).val _=_
  rw [R.receiverSourceTrial_cell hk hsg,receiverSourceCellAffine_inner_edge]
  simp only [zero_sub,lineValue,lineConstant]

/-- Every inner coefficient, including the raw constant before the
single quotient anchor, is determined. The complete inner class is zero. -/
theorem receiverSourceTrial_innerState
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverInnerState hk hsg (R.receiverRestriction k (R.receiverSourceTrial hk hsg))=0 := by
  have htrace : receiverInnerFullTrace hsg
      (R.receiverRestriction k (R.receiverSourceTrial hk hsg))=0 := by
    apply fullTrace_ext <;>
      simp [receiverInnerFullTrace,receiverInnerAnchoredEdge,receiverInnerAnchor,
        R.receiverSourceTrial_innerRawTrace hk hsg,lineValue,lineConstant] <;> rfl
  simp only [receiverInnerState,LinearMap.comp_apply,htrace,map_zero]

end PhysicalModel
end RitzPk.Completion.Planar
