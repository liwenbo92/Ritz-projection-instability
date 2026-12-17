import RitzPk.Completion.Planar.CollarCoercivity
import RitzPk.Completion.Planar.RetainedSharpUpper

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- One scalar is added to all four complete raw velocity traces. -/
def velocityRawEdge (hk : 0 < k) (v : PlanarState k alpha) (c : ℝ) (e : Fin 4) :
    totalDegreeSpace 1 k := physicalTrialEdgeTrace hk v e+lineConstant k c

def velocityLiteralEdge (hk : 0 < k) (v : PlanarState k alpha) (c : ℝ) (e : Fin 4) :
    totalDegreeSpace 1 k := literalCollarPolynomial e (velocityRawEdge hk v c e)

theorem velocityRawEdge_update (hk : 0 < k) (x v : PlanarState k alpha)
    (c epsilon : ℝ) (e : Fin 4) :
    physicalTrialEdgeTrace hk x e+epsilon • velocityRawEdge hk v c e=
      physicalTrialEdgeTrace hk (x+epsilon • v) e+lineConstant k (epsilon*c) := by
  change (physicalTrialEdgeTraceLinear hk alpha e) x+
    epsilon • ((physicalTrialEdgeTraceLinear hk alpha e) v+(lineConstantLinear k) c)=
    (physicalTrialEdgeTraceLinear hk alpha e) (x+epsilon • v)+
      (lineConstantLinear k) (epsilon • c)
  rw [map_add,map_smul,map_smul,smul_add] <;> abel

/-- Actual matched pair on the literal collar, retaining the original
long diagonal and all degree-k coefficients. -/
def velocityPhysicalCollar (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) :
    matchedLocalPk (fun _ : Fin 2 => k)
      (physicalCollarCell (literalCollarStart p e) (literalCollarEdge p e)
        (literalCollarDisplacement alpha p e) p.epsilon) :=
  finitePhysicalCollarTrial hk strip (literalCollarStart p e) (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (literalCollar_cross_nonzero hp e)
    (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
    hp.epsilon_pos hp.epsilon_lt (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e)

theorem velocityPhysicalCollar_root (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((velocityPhysicalCollar hk strip hp x v c e).val 0).val (edgePoint p e t)=
      lineValue (physicalTrialEdgeTrace hk x e) t := by
  rw [← literalCollar_root_point alpha p e t]
  unfold velocityPhysicalCollar finitePhysicalCollarTrial
  rw [physicalCollarTransport_at_map,
    finiteMaterialStripTrial_bottom hk strip _ _ _ _ _ (literalEdgeParameter_mem e t ht)]
  exact literalCollarPolynomial_value e _ t

theorem velocityPhysicalCollar_central (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((velocityPhysicalCollar hk strip hp x v c e).val 1).val (centralEdgePoint alpha p e t)=
      lineValue (physicalTrialEdgeTrace hk (x+p.epsilon • v) e) t+p.epsilon*c := by
  rw [← literalCollar_child_point alpha p e t]
  unfold velocityPhysicalCollar finitePhysicalCollarTrial
  rw [physicalCollarTransport_at_map,
    finiteMaterialStripTrial_top hk strip _ _ _ _ _ (literalEdgeParameter_mem e t ht)]
  change lineValue (literalCollarPolynomial e (physicalTrialEdgeTrace hk x e))
      (literalEdgeParameter e t)+
    p.epsilon*lineValue (literalCollarPolynomial e (velocityRawEdge hk v c e))
      (literalEdgeParameter e t)=_
  rw [literalCollarPolynomial_value,literalCollarPolynomial_value]
  change lineValue (physicalTrialEdgeTrace hk x e+p.epsilon • velocityRawEdge hk v c e) t=_
  rw [velocityRawEdge_update] <;> rfl

theorem velocityPhysicalCollar_left (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((velocityPhysicalCollar hk strip hp x v c e).val 0).val
      (literalRadialPoint alpha p (literalCollarVertices e 0) r)=
      lineValue (literalCollarTrace hk x e) 0+
        p.epsilon*r*lineValue (velocityLiteralEdge hk v c e) 0 := by
  rw [← literalCollar_left_point alpha p e r]
  unfold velocityPhysicalCollar finitePhysicalCollarTrial
  rw [physicalCollarTransport_at_map]
  change ((materialStripBase (literalCollarTrace hk x e)).val 0).val (stripPoint 0 r)+
    p.epsilon*((materialStripDeviation hk strip _ (literalCollarTrace hk x e)
      (velocityLiteralEdge hk v c e)).val 0).val (stripPoint 0 r)=_
  rw [materialStripBase_value,materialStripDeviation_left hk strip _ _ _ r hr]
  ring

theorem velocityPhysicalCollar_right (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((velocityPhysicalCollar hk strip hp x v c e).val 1).val
      (literalRadialPoint alpha p (literalCollarVertices e 1) r)=
      lineValue (literalCollarTrace hk x e) 1+
        p.epsilon*r*lineValue (velocityLiteralEdge hk v c e) 1 := by
  rw [← literalCollar_right_point alpha p e r]
  unfold velocityPhysicalCollar finitePhysicalCollarTrial
  rw [physicalCollarTransport_at_map]
  change ((materialStripBase (literalCollarTrace hk x e)).val 1).val (stripPoint 1 r)+
    p.epsilon*((materialStripDeviation hk strip _ (literalCollarTrace hk x e)
      (velocityLiteralEdge hk v c e)).val 1).val (stripPoint 1 r)=_
  rw [materialStripBase_value,materialStripDeviation_right hk strip _ _ _ r hr]
  ring

/-- Each complete state has the exact cyclic corner compatibility in
literal collar orientation, including the reversed U polynomial. -/
theorem literalCollarTrace_radial (hk : 0 < k) (x : PlanarState k alpha) (j : Fin 4) :
    lineValue (literalCollarTrace hk x (radialRightEdge j)) 1=
      lineValue (literalCollarTrace hk x (radialLeftEdge j)) 0 := by
  let h := planarTraceOfState hk x
  fin_cases j
  · change lineValue h.V 1=lineValue h.U (1-0)
    simpa only [sub_zero] using h.a_match.symm
  · change lineValue h.U (1-1)=lineValue h.F 0
    simpa only [sub_self] using h.r_match
  · exact h.v_match.symm
  · exact h.p_match

theorem velocityLiteralEdge_radial (hk : 0 < k) (v : PlanarState k alpha)
    (c : ℝ) (j : Fin 4) :
    lineValue (velocityLiteralEdge hk v c (radialRightEdge j)) 1=
      lineValue (velocityLiteralEdge hk v c (radialLeftEdge j)) 0 := by
  have h := literalCollarTrace_radial hk v j
  have hvalue (e : Fin 4) (t : ℝ) :
      lineValue (velocityLiteralEdge hk v c e) t=lineValue (literalCollarTrace hk v e) t+c := by
    unfold velocityLiteralEdge velocityRawEdge literalCollarTrace literalCollarPolynomial
    split_ifs <;> rfl
  rw [hvalue,hvalue,h]

theorem velocityPhysicalCollar_radial (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (j : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((velocityPhysicalCollar hk strip hp x v c (radialRightEdge j)).val 1).val
        (literalRadialPoint alpha p j r)=
      ((velocityPhysicalCollar hk strip hp x v c (radialLeftEdge j)).val 0).val
        (literalRadialPoint alpha p j r) := by
  have hright := velocityPhysicalCollar_right hk strip hp x v c (radialRightEdge j) r hr
  have hleft := velocityPhysicalCollar_left hk strip hp x v c (radialLeftEdge j) r hr
  rw [radialRightEdge_vertex] at hright
  rw [radialLeftEdge_vertex] at hleft
  rw [hright,hleft,literalCollarTrace_radial,velocityLiteralEdge_radial]

theorem velocityPhysicalCollar_radial_incident (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (j : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (i l : Fin 2)
    (hi : literalRadialPoint alpha p j r ∈
      physicalCollarCell (literalCollarStart p (radialRightEdge j))
        (literalCollarEdge p (radialRightEdge j))
        (literalCollarDisplacement alpha p (radialRightEdge j)) p.epsilon i)
    (hl : literalRadialPoint alpha p j r ∈
      physicalCollarCell (literalCollarStart p (radialLeftEdge j))
        (literalCollarEdge p (radialLeftEdge j))
        (literalCollarDisplacement alpha p (radialLeftEdge j)) p.epsilon l) :
    ((velocityPhysicalCollar hk strip hp x v c (radialRightEdge j)).val i).val
        (literalRadialPoint alpha p j r)=
      ((velocityPhysicalCollar hk strip hp x v c (radialLeftEdge j)).val l).val
        (literalRadialPoint alpha p j r) := by
  have hright := literalRadialPoint_mem_right alpha p (radialRightEdge j) r hr
  have hleft := literalRadialPoint_mem_left alpha p (radialLeftEdge j) r hr
  rw [radialRightEdge_vertex] at hright
  rw [radialLeftEdge_vertex] at hleft
  calc
    _ = ((velocityPhysicalCollar hk strip hp x v c (radialRightEdge j)).val 1).val
        (literalRadialPoint alpha p j r) :=
      (velocityPhysicalCollar hk strip hp x v c (radialRightEdge j)).property i 1 _ hi hright
    _ = ((velocityPhysicalCollar hk strip hp x v c (radialLeftEdge j)).val 0).val
        (literalRadialPoint alpha p j r) := velocityPhysicalCollar_radial hk strip hp x v c j r hr
    _ = _ := (velocityPhysicalCollar hk strip hp x v c (radialLeftEdge j)).property 0 l _ hleft hl

def velocityRetainedPolynomial (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (i : Fin 10) :
    totalDegreeSpace 2 k :=
  (velocityPhysicalCollar hk strip hp x v c (retainedCollarEdgeIndex i)).val
    (retainedCollarCellIndex i)

theorem velocityRetainedPolynomial_matches (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (i j : Fin 10) (z : E 2)
    (hi : z ∈ frameTriangle alpha p (retainedFrameIndex i))
    (hj : z ∈ frameTriangle alpha p (retainedFrameIndex j)) :
    (velocityRetainedPolynomial hk strip hp x v c i).val z=
      (velocityRetainedPolynomial hk strip hp x v c j).val z := by
  have hmi := retainedFrameCell_subset hp he i hi
  have hmj := retainedFrameCell_subset hp he j hj
  have hcommon : z ∈ convexHull ℝ
      (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
        ((retainedFullLabels i ∩ retainedFullLabels j : Finset (Fin 14)) : Set (Fin 14))) := by
    unfold retainedFullLabels
    rw [← frameTriangles_hull_inter hsg (retainedFrameIndex i) (retainedFrameIndex j)]
    exact ⟨hi,hj⟩
  rcases retained_pair_cases i j with hs|hzero|⟨jv,hsub,horder⟩
  · unfold velocityRetainedPolynomial
    rw [hs]
    rw [hs] at hmi
    exact (velocityPhysicalCollar hk strip hp x v c (retainedCollarEdgeIndex j)).property
      (retainedCollarCellIndex i) (retainedCollarCellIndex j) z hmi hmj
  · rw [hzero] at hcommon
    simp at hcommon
  · have hradial := convexHull_mono (Set.image_mono hsub) hcommon
    obtain ⟨r,hr,hrz⟩ := radialFullHull_parameter alpha p jv z hradial
    subst z
    unfold velocityRetainedPolynomial
    rcases horder with ⟨hiEdge,hjEdge⟩|⟨hiEdge,hjEdge⟩
    · rw [hiEdge,hjEdge]
      rw [hiEdge] at hmi
      rw [hjEdge] at hmj
      exact velocityPhysicalCollar_radial_incident hk strip hp x v c jv r hr
        (retainedCollarCellIndex i) (retainedCollarCellIndex j) hmi hmj
    · rw [hiEdge,hjEdge]
      rw [hiEdge] at hmi
      rw [hjEdge] at hmj
      exact (velocityPhysicalCollar_radial_incident hk strip hp x v c jv r hr
        (retainedCollarCellIndex j) (retainedCollarCellIndex i) hmj hmi).symm

def velocityRetainedField (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    matchedLocalPk (fun _ : Fin 10 => k)
      (fun i => frameTriangle alpha p (retainedFrameIndex i)) :=
  ⟨velocityRetainedPolynomial hk strip hp x v c,
    velocityRetainedPolynomial_matches hk strip hp he hsg x v c⟩

/-- Each actual uncut collar already has the sharp attained coefficient
and its explicit finite-width error. This alone is not a whole-frame
recovery estimate, because the eight receiver cells must also be paid. -/
theorem velocityPhysicalCollar_sharp_error (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/2)
    (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) :
    |matchedEnergy (velocityPhysicalCollar hk strip hp x v c e)
        (velocityPhysicalCollar hk strip hp x v c e)/p.epsilon-
      collarMinimumEnergy hk (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
        (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e)| ≤
      p.epsilon*collarErrorEnergy (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
        (literalCollarTrace hk x e) (materialStripDeviation hk strip
          (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
          (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e)) :=
  finitePhysicalCollarTrial_sharp_recovery hk strip (literalCollarStart p e) (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (literalCollar_cross_nonzero hp e)
    hp.epsilon_pos he (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e)

end RitzPk.Completion.Planar
