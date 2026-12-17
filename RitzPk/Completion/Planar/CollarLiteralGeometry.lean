import RitzPk.Completion.Planar.CollarReversal

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def stripReferenceVertices (i : Fin 2) : Fin 3 → E 2 :=
  if i=0 then ![stripPoint 0 0,stripPoint 1 0,stripPoint 0 1]
  else ![stripPoint 1 0,stripPoint 0 1,stripPoint 1 1]

def stripReferenceWeights (i : Fin 2) (x : E 2) : Fin 3 → ℝ :=
  if i=0 then ![1-x 0-x 1,x 0,x 1] else ![1-x 1,1-x 0,x 0+x 1-1]

theorem stripCell_convex (i : Fin 2) : Convex ℝ (stripCell i) := by
  intro x hx y hy a b ha hb hab
  fin_cases i
  · change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 at hx
    change 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0+y 1 ≤ 1 at hy
    change 0 ≤ a*x 0+b*y 0 ∧ 0 ≤ a*x 1+b*y 1 ∧
      (a*x 0+b*y 0)+(a*x 1+b*y 1) ≤ 1
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),?_⟩
    have h0 := mul_le_mul_of_nonneg_left hx.2.2 ha
    have h1 := mul_le_mul_of_nonneg_left hy.2.2 hb
    nlinarith
  · change x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1 at hx
    change y 0 ≤ 1 ∧ y 1 ≤ 1 ∧ 1 ≤ y 0+y 1 at hy
    change a*x 0+b*y 0 ≤ 1 ∧ a*x 1+b*y 1 ≤ 1 ∧
      1 ≤ (a*x 0+b*y 0)+(a*x 1+b*y 1)
    have h00 := mul_le_mul_of_nonneg_left hx.1 ha
    have h01 := mul_le_mul_of_nonneg_left hy.1 hb
    have h10 := mul_le_mul_of_nonneg_left hx.2.1 ha
    have h11 := mul_le_mul_of_nonneg_left hy.2.1 hb
    have h20 := mul_le_mul_of_nonneg_left hx.2.2 ha
    have h21 := mul_le_mul_of_nonneg_left hy.2.2 hb
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem stripReferenceVertices_mem (i : Fin 2) (j : Fin 3) :
    stripReferenceVertices i j ∈ stripCell i := by
  fin_cases i <;> fin_cases j <;> norm_num [stripReferenceVertices,stripCell,stripPoint]

theorem stripReferenceWeights_nonnegative (i : Fin 2) (x : E 2)
    (hx : x ∈ stripCell i) (j : Fin 3) : 0 ≤ stripReferenceWeights i x j := by
  fin_cases i
  · change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 at hx
    fin_cases j <;> simp [stripReferenceWeights] <;> linarith [hx.1,hx.2.1,hx.2.2]
  · change x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1 at hx
    fin_cases j <;> simp [stripReferenceWeights] <;> linarith [hx.1,hx.2.1,hx.2.2]

theorem stripReferenceWeights_sum (i : Fin 2) (x : E 2) :
    (∑ j : Fin 3, stripReferenceWeights i x j)=1 := by
  fin_cases i <;> simp [stripReferenceWeights,Fin.sum_univ_succ] <;> ring

theorem stripReferenceWeights_reconstruct (i : Fin 2) (x : E 2) :
    (∑ j : Fin 3, stripReferenceWeights i x j • stripReferenceVertices i j)=x := by
  ext a
  fin_cases i <;> fin_cases a <;>
    simp [stripReferenceWeights,stripReferenceVertices,Fin.sum_univ_succ,stripPoint,
      PiLp.add_apply,PiLp.smul_apply] <;> ring

theorem stripCell_eq_convexHull (i : Fin 2) :
    stripCell i=convexHull ℝ (range (stripReferenceVertices i)) := by
  apply Subset.antisymm
  · intro x hx
    rw [← stripReferenceWeights_reconstruct i x]
    exact (convex_convexHull ℝ _).sum_mem
      (fun j _ => stripReferenceWeights_nonnegative i x hx j)
      (stripReferenceWeights_sum i x)
      (fun j _ => subset_convexHull ℝ _ (mem_range_self j))
  · exact convexHull_min (by rintro x ⟨j,rfl⟩; exact stripReferenceVertices_mem i j)
      (stripCell_convex i)

theorem physicalCollarCell_eq_convexHull (A edge D : E 2) (epsilon : ℝ) (i : Fin 2) :
    physicalCollarCell A edge D epsilon i=
      convexHull ℝ (range (fun j => collarCellMap A edge D epsilon i (stripReferenceVertices i j))) := by
  rw [physicalCollarCell,stripCell_eq_convexHull,
    (collarCellMap A edge D epsilon i).image_convexHull,← Set.range_comp']

/-- F,U,V,B labels remain fixed. Only U's material orientation is reversed. -/
def literalCollarVertices : Fin 4 → Fin 2 → Fin 4 := ![![1,2],![0,1],![3,0],![2,3]]

def literalCollarStart (p : Parameters) (e : Fin 4) : E 2 :=
  ofPoint (RitzPk.PlanarGeometry.parent p.u (literalCollarVertices e 0))

def literalCollarEdge (p : Parameters) (e : Fin 4) : E 2 :=
  ofPoint (RitzPk.PlanarGeometry.parent p.u (literalCollarVertices e 1))-literalCollarStart p e

def literalCollarDisplacement (alpha : ℝ) (p : Parameters) (e : Fin 4) : E 2 :=
  ofPoint (RitzPk.PlanarGeometry.center alpha p.u p.eta)-literalCollarStart p e

theorem literalCollar_cross (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    planeCross (literalCollarEdge p e) (literalCollarDisplacement alpha p e)=
      if e=1 then -physicalEdgeSignedDet alpha p.u p.eta e
      else physicalEdgeSignedDet alpha p.u p.eta e := by
  fin_cases e <;>
    norm_num [literalCollarEdge,literalCollarDisplacement,literalCollarStart,
      literalCollarVertices,physicalEdgeSignedDet,physicalEdgeVector,edgeVertices,
      planeCross,ofPoint,RitzPk.PlanarGeometry.det,PiLp.sub_apply] <;> ring

theorem literalCollar_cross_nonzero (hp : Positive alpha p) (e : Fin 4) :
    planeCross (literalCollarEdge p e) (literalCollarDisplacement alpha p e) ≠ 0 := by
  rw [literalCollar_cross]
  split_ifs
  · exact neg_ne_zero.mpr (physicalEdgeSignedDet_nonzero hp e)
  · exact physicalEdgeSignedDet_nonzero hp e

theorem literalCollar_lengthSq (p : Parameters) (e : Fin 4) :
    collarEdgeLengthSq (literalCollarEdge p e)=physicalEdgeLengthSq p.u e := by
  fin_cases e <;> norm_num [collarEdgeLengthSq,literalCollarEdge,literalCollarStart,
    literalCollarVertices,physicalEdgeLengthSq,physicalEdgeVector,edgeVertices,
    ofPoint,PiLp.sub_apply] <;> ring

theorem literalCollar_height (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    collarGeometricHeight (literalCollarEdge p e) (literalCollarDisplacement alpha p e)=
      physicalEdgeHeight alpha p.u p.eta e := by
  unfold collarGeometricHeight physicalEdgeHeight
  rw [literalCollar_cross,literalCollar_lengthSq]
  split_ifs <;> simp only [abs_neg]

theorem literalCollar_center (hp : Positive alpha p) (e : Fin 4) :
    collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e)=
      if e=1 then 1-physicalEdgeCenter alpha p.u p.eta e
      else physicalEdgeCenter alpha p.u p.eta e := by
  have hL := (physicalEdgeLengthSq_positive hp e).ne'
  unfold collarGeometricCenter
  rw [literalCollar_lengthSq]
  unfold physicalEdgeCenter
  by_cases hi : e = 1
  · rw [if_pos hi,one_sub_div hL]
    congr 1
    subst e
    norm_num [literalCollarEdge,literalCollarDisplacement,literalCollarStart,
      literalCollarVertices,physicalEdgeLengthSq,physicalEdgeTangentialNumerator,
      physicalEdgeVector,edgeVertices,ofPoint,PiLp.sub_apply]
    ring
  · rw [if_neg hi]
    congr 1
    fin_cases e <;> norm_num at hi
    all_goals norm_num [literalCollarEdge,literalCollarDisplacement,literalCollarStart,
      literalCollarVertices,physicalEdgeTangentialNumerator,physicalEdgeVector,
      edgeVertices,ofPoint,PiLp.sub_apply] <;> ring

def literalCollarPolynomial (e : Fin 4) (q : totalDegreeSpace 1 k) : totalDegreeSpace 1 k :=
  if e=1 then lineReverse q else q

def literalCollarTrace (hk : 0 < k) (x : PlanarState k alpha) (e : Fin 4) :
    totalDegreeSpace 1 k := literalCollarPolynomial e (physicalTrialEdgeTrace hk x e)

def literalCollarVelocity (hk : 0 < k) (eta : ℝ) (x : PlanarState k alpha) (e : Fin 4) :
    totalDegreeSpace 1 k := literalCollarPolynomial e (physicalTrialRawEdgeVelocity hk eta x e)

theorem literalCollar_action (hk : 0 < k) (hp : Positive alpha p)
    (x : PlanarState k alpha) (e : Fin 4) :
    collarGeometricHeight (literalCollarEdge p e) (literalCollarDisplacement alpha p e)*
        lineL2Pair (lineDerivative (literalCollarTrace hk x e))
          (lineDerivative (literalCollarTrace hk x e))+
      (collarGeometricHeight (literalCollarEdge p e) (literalCollarDisplacement alpha p e))⁻¹*
        stripPair k (materialStripMismatch hk
          (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
          (literalCollarTrace hk x e) (literalCollarVelocity hk p.eta x e))
        (materialStripMismatch hk
          (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
          (literalCollarTrace hk x e) (literalCollarVelocity hk p.eta x e))=
      physicalEdgeHeight alpha p.u p.eta e*
        lineL2Pair (lineDerivative (physicalTrialEdgeTrace hk x e))
          (lineDerivative (physicalTrialEdgeTrace hk x e))+
      (physicalEdgeHeight alpha p.u p.eta e)⁻¹*
        stripPair k (physicalTrialEdgeMismatch hk p x e) (physicalTrialEdgeMismatch hk p x e) := by
  rw [literalCollar_height,literalCollar_center hp]
  unfold literalCollarTrace literalCollarVelocity literalCollarPolynomial
  by_cases he : e=1
  · simp only [if_pos he]
    exact collarAction_reverse hk _ _ _ _
  · simp only [if_neg he]
    rfl

theorem literalCollar_mapped_vertices (alpha : ℝ) (p : Parameters) (e : Fin 4) (i : Fin 2) :
    (fun j => collarCellMap (literalCollarStart p e) (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) p.epsilon i (stripReferenceVertices i j))=
      if i=0 then ![
        ofPoint (RitzPk.PlanarGeometry.parent p.u (literalCollarVertices e 0)),
        ofPoint (RitzPk.PlanarGeometry.parent p.u (literalCollarVertices e 1)),
        ofPoint (RitzPk.PlanarGeometry.centralChild alpha p.u p.eta p.epsilon
          (literalCollarVertices e 0))]
      else ![
        ofPoint (RitzPk.PlanarGeometry.parent p.u (literalCollarVertices e 1)),
        ofPoint (RitzPk.PlanarGeometry.centralChild alpha p.u p.eta p.epsilon
          (literalCollarVertices e 0)),
        ofPoint (RitzPk.PlanarGeometry.centralChild alpha p.u p.eta p.epsilon
          (literalCollarVertices e 1))] := by
  funext j
  fin_cases i <;> fin_cases j <;> ext a <;> fin_cases a <;>
    simp [collarCellMap,collarCellLinear,collarOrigin,collarColumnT,collarColumnR,
      planeColumns,stripReferenceVertices,stripPoint,literalCollarStart,literalCollarEdge,
      literalCollarDisplacement,ofPoint,RitzPk.PlanarGeometry.centralChild,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring

def wholeCollarFrameIndex : Fin 6 → Fin 18 := ![2,0,1,8,9,7]
def wholeCollarEdgeIndex : Fin 6 → Fin 4 := ![0,1,1,2,2,3]
def wholeCollarCellIndex : Fin 6 → Fin 2 := ![0,0,1,0,1,1]

theorem range_three_vertices (v : Fin 3 → E 2) :
    range v = {v 0, v 1, v 2} := by
  ext x
  simp [Set.mem_range,Fin.exists_fin_succ,eq_comm]

/-- Exact equality with the six retained original cells that were not
subdivided at the source. In particular faces 0/1 retain their U diagonal. -/
theorem six_literal_frame_cells (alpha : ℝ) (p : Parameters) (j : Fin 6) :
    physicalCollarCell (literalCollarStart p (wholeCollarEdgeIndex j))
      (literalCollarEdge p (wholeCollarEdgeIndex j))
      (literalCollarDisplacement alpha p (wholeCollarEdgeIndex j)) p.epsilon
      (wholeCollarCellIndex j)=frameTriangle alpha p (wholeCollarFrameIndex j) := by
  rw [physicalCollarCell_eq_convexHull,literalCollar_mapped_vertices]
  unfold frameTriangle
  apply congrArg (convexHull ℝ)
  rw [range_three_vertices,range_three_vertices]
  fin_cases j
  · rfl
  · rfl
  · rw [Set.pair_comm]; rfl
  · rfl
  · rw [Set.pair_comm]; rfl
  · rw [Set.pair_comm]; rfl

/-- Complete actual two-cell field on each literal uncut collar. Only U's
full polynomial coordinate is reversed; the finite element degree is unchanged. -/
def literalPhysicalCollarTrial (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) :
    matchedLocalPk (fun _ : Fin 2 => k)
      (physicalCollarCell (literalCollarStart p e) (literalCollarEdge p e)
        (literalCollarDisplacement alpha p e) p.epsilon) :=
  finitePhysicalCollarTrial hk strip (literalCollarStart p e) (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (literalCollar_cross_nonzero hp e)
    (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
    hp.epsilon_pos hp.epsilon_lt (literalCollarTrace hk x e) (literalCollarVelocity hk p.eta x e)

def literalCollarError (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) (x : PlanarState k alpha) : ℝ :=
  ∑ e : Fin 4, collarErrorEnergy (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
    (literalCollarTrace hk x e) (materialStripDeviation hk strip
      (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
      (literalCollarTrace hk x e) (literalCollarVelocity hk p.eta x e))

theorem literalPhysicalCollars_energy_bound (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/2) (x : PlanarState k alpha) :
    (∑ e : Fin 4, matchedEnergy (literalPhysicalCollarTrial hk strip hp x e)
      (literalPhysicalCollarTrial hk strip hp x e)) ≤
      p.epsilon*(physicalTrialLeadingCollarCost hk p x+
        p.epsilon*literalCollarError hk strip alpha p x) := by
  have hcell (e : Fin 4) := finitePhysicalCollarTrial_energy_bound hk strip
    (literalCollarStart p e) (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
    (literalCollar_cross_nonzero hp e) hp.epsilon_pos he
    (literalCollarTrace hk x e) (literalCollarVelocity hk p.eta x e)
  dsimp only at hcell
  simp_rw [literalCollar_action hk hp x] at hcell
  calc
    _ ≤ ∑ e : Fin 4, p.epsilon*(
        (physicalEdgeHeight alpha p.u p.eta e*
          lineL2Pair (lineDerivative (physicalTrialEdgeTrace hk x e))
            (lineDerivative (physicalTrialEdgeTrace hk x e))+
          (physicalEdgeHeight alpha p.u p.eta e)⁻¹*
            stripPair k (physicalTrialEdgeMismatch hk p x e) (physicalTrialEdgeMismatch hk p x e))+
        p.epsilon*collarErrorEnergy (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
          (literalCollarTrace hk x e) (materialStripDeviation hk strip
            (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
            (literalCollarTrace hk x e) (literalCollarVelocity hk p.eta x e))) :=
      Finset.sum_le_sum (fun e _ => hcell e)
    _ = _ := by simp only [physicalTrialLeadingCollarCost,literalCollarError,
      Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_assoc]

end RitzPk.Completion.Planar
