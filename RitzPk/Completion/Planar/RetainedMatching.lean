import RitzPk.Completion.Planar.ReceiverInterpolation

/-!
# Whole-cell matching of the ten retained collar polynomials

The actual full-sign complex identifies every closed intersection with
the hull of its common source labels. A finite incidence certificate
then leaves only three cases: the same original collar, an empty
intersection, or a subset of one complete radial edge. The first uses
the already matched two-triangle collar; the last uses the exact full
radial trace identity. No pointwise corner test is substituted for a
polynomial identity on a shared edge.

-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem frameTriangles_hull_inter
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i j : Fin 18) :
    frameTriangle alpha p i ∩ frameTriangle alpha p j=
      convexHull ℝ (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
        ((fullLabels (RitzPk.PlanarGeometry.frameIndex i) ∩
          fullLabels (RitzPk.PlanarGeometry.frameIndex j) : Finset (Fin 14)) :
            Set (Fin 14))) := by
  rw [← receiverInterpolationIndex_frame_hull hsg i,
    ← receiverInterpolationIndex_frame_hull hsg j]
  change convexHull ℝ
      (((receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex i)).val) : Set (E 2)) ∩
    convexHull ℝ
      (((receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex j)).val) : Set (E 2))=_
  rw [(receiverInterpolationComplex alpha p hsg).convexHull_inter_convexHull
    (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex i)).property.1
    (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex j)).property.1,
    receiverInterpolationIndex_vertices,receiverInterpolationIndex_vertices,
    ← Set.image_inter (euclideanFullVertex_injective alpha p.u p.eta p.zeta p.epsilon hsg),
    Finset.coe_inter]

def retainedFullLabels (i : Fin 10) : Finset (Fin 14) :=
  fullLabels (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex i))

def radialFullLabels : Fin 4 → Finset (Fin 14) :=
  ![{0,4},{1,5},{2,6},{3,7}]

/-- For each parent vertex, the collar ending and the collar beginning
there, in the literal orientation with U fully reversed. -/
def radialRightEdge : Fin 4 → Fin 4 := ![2,1,0,3]
def radialLeftEdge : Fin 4 → Fin 4 := ![1,0,3,2]

theorem radialRightEdge_vertex (v : Fin 4) :
    literalCollarVertices (radialRightEdge v) 1=v := by fin_cases v <;> rfl

theorem radialLeftEdge_vertex (v : Fin 4) :
    literalCollarVertices (radialLeftEdge v) 0=v := by fin_cases v <;> rfl

/-- Exact finite incidence statement. It also handles vertex-only
cross-collar intersections, as subsets of the correct entire radial edge. -/
theorem retained_pair_cases : ∀ i j : Fin 10,
    retainedCollarEdgeIndex i=retainedCollarEdgeIndex j ∨
    retainedFullLabels i ∩ retainedFullLabels j=∅ ∨
    ∃ v : Fin 4, retainedFullLabels i ∩ retainedFullLabels j ⊆ radialFullLabels v ∧
      ((retainedCollarEdgeIndex i=radialRightEdge v ∧
        retainedCollarEdgeIndex j=radialLeftEdge v) ∨
       (retainedCollarEdgeIndex i=radialLeftEdge v ∧
        retainedCollarEdgeIndex j=radialRightEdge v)) := by decide +kernel

theorem radialFullLabels_image (alpha : ℝ) (p : Parameters) (v : Fin 4) :
    euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
      (radialFullLabels v : Set (Fin 14))=
    {ofPoint (parent p.u v),ofPoint (centralChild alpha p.u p.eta p.epsilon v)} := by
  have h (a b : Fin 14) :
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon '' (↑({a,b} : Finset _) : Set _) =
      {euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon a,
       euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon b} := by
    simp [Set.image_insert_eq,Set.image_singleton]
  fin_cases v
  · exact h 0 4
  · exact h 1 5
  · exact h 2 6
  · exact h 3 7

theorem literalRadialPoint_eq_lineMap (alpha : ℝ) (p : Parameters) (v : Fin 4) (r : ℝ) :
    literalRadialPoint alpha p v r=
      AffineMap.lineMap (ofPoint (parent p.u v))
        (ofPoint (centralChild alpha p.u p.eta p.epsilon v)) r := by
  ext a
  fin_cases a <;>
    simp [literalRadialPoint,AffineMap.lineMap_apply,ofPoint,centralChild,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring

theorem radialFullHull_parameter (alpha : ℝ) (p : Parameters) (v : Fin 4) (z : E 2)
    (hz : z ∈ convexHull ℝ
      (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
        (radialFullLabels v : Set (Fin 14)))) :
    ∃ r : ℝ, r ∈ Icc (0:ℝ) 1 ∧ literalRadialPoint alpha p v r=z := by
  rw [radialFullLabels_image,convexHull_pair,segment_eq_image_lineMap] at hz
  obtain ⟨r,hr,he⟩ := hz
  exact ⟨r,hr,(literalRadialPoint_eq_lineMap alpha p v r).trans he⟩

theorem literalRadialPoint_mem_left (alpha : ℝ) (p : Parameters) (e : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    literalRadialPoint alpha p (literalCollarVertices e 0) r ∈
      physicalCollarCell (literalCollarStart p e) (literalCollarEdge p e)
        (literalCollarDisplacement alpha p e) p.epsilon 0 := by
  refine ⟨stripPoint 0 r,?_,literalCollar_left_point alpha p e r⟩
  change 0 ≤ (0:ℝ) ∧ 0 ≤ r ∧ 0+r ≤ 1
  exact ⟨le_rfl,hr.1,by simpa using hr.2⟩

theorem literalRadialPoint_mem_right (alpha : ℝ) (p : Parameters) (e : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    literalRadialPoint alpha p (literalCollarVertices e 1) r ∈
      physicalCollarCell (literalCollarStart p e) (literalCollarEdge p e)
        (literalCollarDisplacement alpha p e) p.epsilon 1 := by
  refine ⟨stripPoint 1 r,?_,literalCollar_right_point alpha p e r⟩
  change (1:ℝ) ≤ 1 ∧ r ≤ 1 ∧ 1 ≤ 1+r
  exact ⟨le_rfl,hr.2,by linarith [hr.1]⟩

theorem literalCollar_radial_reference (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (v : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((literalPhysicalCollarTrial hk strip hp x (radialRightEdge v)).val 1).val
        (literalRadialPoint alpha p v r)=
      ((literalPhysicalCollarTrial hk strip hp x (radialLeftEdge v)).val 0).val
        (literalRadialPoint alpha p v r) := by
  obtain ⟨h2,h3,h0,h1⟩ := literalPhysicalCollarTrial_radial_matches hk strip hp x r hr
  fin_cases v
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Full radial matching for arbitrary incident cells in the two
adjacent collars. Internal diagonal matching moves to the known radial
owner before the complete radial formula is applied. -/
theorem literalCollar_radial_incident (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (v : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (i j : Fin 2)
    (hi : literalRadialPoint alpha p v r ∈
      physicalCollarCell (literalCollarStart p (radialRightEdge v))
        (literalCollarEdge p (radialRightEdge v))
        (literalCollarDisplacement alpha p (radialRightEdge v)) p.epsilon i)
    (hj : literalRadialPoint alpha p v r ∈
      physicalCollarCell (literalCollarStart p (radialLeftEdge v))
        (literalCollarEdge p (radialLeftEdge v))
        (literalCollarDisplacement alpha p (radialLeftEdge v)) p.epsilon j) :
    ((literalPhysicalCollarTrial hk strip hp x (radialRightEdge v)).val i).val
        (literalRadialPoint alpha p v r)=
      ((literalPhysicalCollarTrial hk strip hp x (radialLeftEdge v)).val j).val
        (literalRadialPoint alpha p v r) := by
  have hright := literalRadialPoint_mem_right alpha p (radialRightEdge v) r hr
  have hleft := literalRadialPoint_mem_left alpha p (radialLeftEdge v) r hr
  rw [radialRightEdge_vertex] at hright
  rw [radialLeftEdge_vertex] at hleft
  calc
    _ = ((literalPhysicalCollarTrial hk strip hp x (radialRightEdge v)).val 1).val
        (literalRadialPoint alpha p v r) :=
      (literalPhysicalCollarTrial hk strip hp x (radialRightEdge v)).property i 1 _ hi hright
    _ = ((literalPhysicalCollarTrial hk strip hp x (radialLeftEdge v)).val 0).val
        (literalRadialPoint alpha p v r) := literalCollar_radial_reference hk strip hp x v r hr
    _ = _ := (literalPhysicalCollarTrial hk strip hp x (radialLeftEdge v)).property 0 j _ hleft hj

theorem retainedCollarPolynomial_matches (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i j : Fin 10) (z : E 2)
    (hi : z ∈ frameTriangle alpha p (retainedFrameIndex i))
    (hj : z ∈ frameTriangle alpha p (retainedFrameIndex j)) :
    (retainedCollarPolynomial hk strip hp x i).val z=
      (retainedCollarPolynomial hk strip hp x j).val z := by
  have hmi := retainedFrameCell_subset hp he i hi
  have hmj := retainedFrameCell_subset hp he j hj
  have hcommon : z ∈ convexHull ℝ
      (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
        ((retainedFullLabels i ∩ retainedFullLabels j : Finset (Fin 14)) : Set (Fin 14))) := by
    unfold retainedFullLabels
    rw [← frameTriangles_hull_inter hsg (retainedFrameIndex i) (retainedFrameIndex j)]
    exact ⟨hi,hj⟩
  rcases retained_pair_cases i j with hs|hzero|⟨v,hsub,horder⟩
  · unfold retainedCollarPolynomial
    rw [hs]
    rw [hs] at hmi
    exact (literalPhysicalCollarTrial hk strip hp x (retainedCollarEdgeIndex j)).property
      (retainedCollarCellIndex i) (retainedCollarCellIndex j) z hmi hmj
  · rw [hzero] at hcommon
    simp at hcommon
  · have hradial := convexHull_mono (Set.image_mono hsub) hcommon
    obtain ⟨r,hr,hrz⟩ := radialFullHull_parameter alpha p v z hradial
    subst z
    unfold retainedCollarPolynomial
    rcases horder with ⟨hiEdge,hjEdge⟩|⟨hiEdge,hjEdge⟩
    · rw [hiEdge,hjEdge]
      rw [hiEdge] at hmi
      rw [hjEdge] at hmj
      exact literalCollar_radial_incident hk strip hp x v r hr
        (retainedCollarCellIndex i) (retainedCollarCellIndex j) hmi hmj
    · rw [hiEdge,hjEdge]
      rw [hiEdge] at hmi
      rw [hjEdge] at hmj
      exact (literalCollar_radial_incident hk strip hp x v r hr
        (retainedCollarCellIndex j) (retainedCollarCellIndex i) hmj hmi).symm

def retainedCollarField (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    matchedLocalPk (fun _ : Fin 10 => k)
      (fun i => frameTriangle alpha p (retainedFrameIndex i)) :=
  ⟨retainedCollarPolynomial hk strip hp x,
    retainedCollarPolynomial_matches hk strip hp he hsg x⟩

/- Whole boundary edges of the trial patch. -/
open RitzMain.Geometry.OrderedRefinement

def trialRootOwner : Fin 4 → Fin 10 := ![2,0,8,5]
def trialRootCorner : Fin 4 → Fin 2 → Fin 3 := ![![0,1],![1,0],![0,1],![0,1]]
def trialCentralOwner : Fin 4 → Fin 10 := ![3,1,9,7]
def trialCentralCorner : Fin 4 → Fin 2 → Fin 3 := ![![1,0],![1,2],![2,1],![2,1]]

theorem trialRootOwner_vertex (alpha : ℝ) (p : Parameters) (e : Fin 4) (a : Fin 2) :
    ofPoint (frameVertices alpha p.u p.eta p.zeta p.epsilon
      (frameFaces (retainedFrameIndex (trialRootOwner e)) (trialRootCorner e a)))=
      ofPoint (parent p.u (edgeVertices e a)) := by
  fin_cases e <;> fin_cases a <;> rfl

theorem trialCentralOwner_vertex (alpha : ℝ) (p : Parameters) (e : Fin 4) (a : Fin 2) :
    ofPoint (frameVertices alpha p.u p.eta p.zeta p.epsilon
      (frameFaces (retainedFrameIndex (trialCentralOwner e)) (trialCentralCorner e a)))=
      ofPoint (centralChild alpha p.u p.eta p.epsilon (edgeVertices e a)) := by
  fin_cases e <;> fin_cases a <;> rfl

theorem trialRootOwner_mem (alpha : ℝ) (p : Parameters) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    edgePoint p e t ∈ frameTriangle alpha p (retainedFrameIndex (trialRootOwner e)) := by
  have hv (a : Fin 2) : ofPoint (parent p.u (edgeVertices e a)) ∈
      frameTriangle alpha p (retainedFrameIndex (trialRootOwner e)) := by
    apply subset_convexHull ℝ _
    exact ⟨trialRootCorner e a,trialRootOwner_vertex alpha p e a⟩
  exact (convex_convexHull ℝ _) (hv 0) (hv 1) (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem trialCentralOwner_mem (alpha : ℝ) (p : Parameters) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    centralEdgePoint alpha p e t ∈
      frameTriangle alpha p (retainedFrameIndex (trialCentralOwner e)) := by
  have hv (a : Fin 2) : ofPoint (centralChild alpha p.u p.eta p.epsilon (edgeVertices e a)) ∈
      frameTriangle alpha p (retainedFrameIndex (trialCentralOwner e)) := by
    apply subset_convexHull ℝ _
    exact ⟨trialCentralCorner e a,trialCentralOwner_vertex alpha p e a⟩
  exact (convex_convexHull ℝ _) (hv 0) (hv 1) (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem trialSimilarity_affine_combination (F : ChildSimilarity 2)
    (a b : E 2) (t : ℝ) :
    F.apply ((1-t) • a+t • b)=(1-t) • F.apply a+t • F.apply b := by
  simp only [ChildSimilarity.apply,map_add,map_smul,smul_add,smul_smul]
  module

theorem trialModel_central_edge (R : PhysicalModel alpha p) (e : Fin 4) (t : ℝ) :
    (R.geometry.child (R.childIndex 0)).apply (edgePoint p e t)=
      centralEdgePoint alpha p e t := by
  change (R.geometry.child (R.childIndex 0)).apply
    ((1-t) • ofPoint (parent p.u (edgeVertices e 0))+
      t • ofPoint (parent p.u (edgeVertices e 1)))=_
  rw [trialSimilarity_affine_combination,R.central_vertices,R.central_vertices]
  rfl

def trialReceiverChildPoint (alpha : ℝ) (p : Parameters) (e : Fin 4) (t : ℝ) : E 2 :=
  (1-t) • ofPoint (placement alpha p.u p.eta p.epsilon
      (receiverChild p.u p.eta p.zeta (edgeVertices e 0)))+
    t • ofPoint (placement alpha p.u p.eta p.epsilon
      (receiverChild p.u p.eta p.zeta (edgeVertices e 1)))

theorem trialModel_receiver_edge (R : PhysicalModel alpha p) (e : Fin 4) (t : ℝ) :
    (R.geometry.child (R.childIndex 1)).apply (edgePoint p e t)=
      trialReceiverChildPoint alpha p e t := by
  change (R.geometry.child (R.childIndex 1)).apply
    ((1-t) • ofPoint (parent p.u (edgeVertices e 0))+
      t • ofPoint (parent p.u (edgeVertices e 1)))=_
  rw [trialSimilarity_affine_combination,R.receiver_vertices,R.receiver_vertices]
  rfl

/-- Actual receiver-cap incidence of each whole child edge. -/
theorem trialReceiverChildPoint_mem_cap
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    trialReceiverChildPoint alpha p e t ∈
      simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
        (receiverInterpolationIndex hsg (capIndex 1 (traceEdgeCapOwner e))) := by
  have hv (a : Fin 2) : ofPoint (placement alpha p.u p.eta p.epsilon
      (receiverChild p.u p.eta p.zeta (edgeVertices e a))) ∈
      ((receiverInterpolationIndex hsg (capIndex 1 (traceEdgeCapOwner e))).val : Set (E 2)) := by
    rw [receiverInterpolationIndex_vertices]
    refine ⟨⟨10 + (edgeVertices e a).val,by omega⟩,?_,?_⟩
    · fin_cases e <;> fin_cases a <;> decide +kernel
    · fin_cases e <;> fin_cases a <;> rfl
  exact (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (hv 0)) (subset_convexHull ℝ _ (hv 1))
    (sub_nonneg.mpr ht.2) ht.1 (by ring)

end RitzPk.Completion.Planar
