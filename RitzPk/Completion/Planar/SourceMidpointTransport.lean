import RitzPk.Completion.Planar.MidpointGeometry
import RitzPk.Completion.Planar.RetainedTraces

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def sourceMidpointOwner : Fin 4 → Fin 4 → Fin 10 :=
  ![![2,2,4,3],![0,0,1,1],![8,8,9,9],![5,6,7,7]]

theorem sourceMidpointOwner_edge (e j : Fin 4) :
    retainedCollarEdgeIndex (sourceMidpointOwner e j)=e := by
  fin_cases e <;> fin_cases j <;> rfl

theorem sourceMidpointOwner_cell (e j : Fin 4) :
    retainedCollarCellIndex (sourceMidpointOwner e j)=midpointParentCell j := by
  fin_cases e <;> fin_cases j <;> rfl

theorem sourceMidpointOwner_root (e : Fin 4) : sourceMidpointOwner e 0=trialRootOwner e := by
  fin_cases e <;> rfl

theorem sourceMidpointOwner_central (e : Fin 4) : sourceMidpointOwner e 3=trialCentralOwner e := by
  fin_cases e <;> rfl

def sourceMidpointShearConstant (w : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,0,1+2*w,1-2*w],![0,0,1,1],![0,0,1,1],![0,2*w,1,1]]

def sourceMidpointShearT (w : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,0,-(1+2*w),-1],![0,0,-1,-1],![0,0,-1,-1],![0,-2*w,-1,-1]]

def sourceMidpointShearR (w : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,0,-(1+2*w),-1+2*w],![0,0,-1,-1],![0,0,-1,-1],![2*w,-2*w,-1,-1]]

def sourceMidpointShear (w : ℝ) (e j : Fin 4) (x : E 2) : ℝ :=
  sourceMidpointShearConstant w e j+sourceMidpointShearT w e j*x 0+
    sourceMidpointShearR w e j*x 1

def sourceMidpointMap (alpha : ℝ) (p : Parameters) (e j : Fin 4) : E 2 →ᵃ[ℝ] E 2 :=
  let w := RitzPk.PlanarGeometry.cutWeight alpha p.eta
  AffineMap.const ℝ _ (literalCollarStart p e+
    (p.epsilon*sourceMidpointShearConstant w e j) • literalCollarEdge p e)+
      (planeColumns
        ((1+p.epsilon*sourceMidpointShearT w e j) • literalCollarEdge p e)
        (p.epsilon • (literalCollarDisplacement alpha p e+
          sourceMidpointShearR w e j • literalCollarEdge p e))).toAffineMap

theorem sourceMidpointMap_value (alpha : ℝ) (p : Parameters) (e j : Fin 4) (x : E 2) :
    sourceMidpointMap alpha p e j x=literalCollarStart p e+x 0 • literalCollarEdge p e+
      p.epsilon • (x 1 • literalCollarDisplacement alpha p e+
        sourceMidpointShear (RitzPk.PlanarGeometry.cutWeight alpha p.eta) e j x •
          literalCollarEdge p e) := by
  ext a
  simp [sourceMidpointMap,sourceMidpointShear,planeColumns,
    PiLp.add_apply,PiLp.smul_apply]
  ring

theorem collarCellMap_material_value (A edge D : E 2) (epsilon : ℝ)
    (i : Fin 2) (x : E 2) :
    collarCellMap A edge D epsilon i x=A+x 0 • edge+
      epsilon • (x 1 • D+(collarUpperFlag i*(1-x 0-x 1)) • edge) := by
  ext a
  fin_cases i <;>
    simp [collarCellMap,collarOrigin,collarCellLinear,collarColumnT,collarColumnR,
      collarUpperFlag,planeColumns,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring

def sourceMidpointIsCut (e j : Fin 4) : Prop :=
  (e=0 ∧ 2 ≤ j.val) ∨ (e=3 ∧ j.val<2)

theorem sourceMidpoint_regular_map (alpha : ℝ) (p : Parameters) (e j : Fin 4)
    (h : ¬sourceMidpointIsCut e j) :
    sourceMidpointMap alpha p e j=retainedMaterialMap alpha p (sourceMidpointOwner e j) := by
  apply AffineMap.ext
  intro x
  have hs : sourceMidpointShear (RitzPk.PlanarGeometry.cutWeight alpha p.eta) e j x=
      collarUpperFlag (midpointParentCell j)*(1-x 0-x 1) := by
    fin_cases e <;> fin_cases j <;> norm_num [sourceMidpointIsCut,Fin.ext_iff] at h
    all_goals simp [sourceMidpointShear,sourceMidpointShearConstant,
      sourceMidpointShearT,sourceMidpointShearR,midpointParentCell,collarUpperFlag] <;> ring
  simp only [sourceMidpointMap_value,retainedMaterialMap,sourceMidpointOwner_edge,
    sourceMidpointOwner_cell,collarCellMap_material_value,hs]

theorem retainedUncutMaterialCell (i : Fin 10)
    (hi : i≠3 ∧ i≠4 ∧ i≠5 ∧ i≠6) :
    retainedMaterialCell alpha p i=stripCell (retainedCollarCellIndex i) := by
  rw [stripCell_eq_convexHull]
  unfold retainedMaterialCell
  apply congrArg (convexHull ℝ)
  rw [range_three_vertices,range_three_vertices]
  fin_cases i <;> norm_num [Fin.ext_iff] at hi
  all_goals first | rfl | rw [Set.pair_comm]; rfl

theorem sourceMidpoint_regular_uncut (e j : Fin 4) (h : ¬sourceMidpointIsCut e j) :
    sourceMidpointOwner e j≠3 ∧ sourceMidpointOwner e j≠4 ∧
      sourceMidpointOwner e j≠5 ∧ sourceMidpointOwner e j≠6 := by
  have hall : ∀ e j : Fin 4, ¬sourceMidpointIsCut e j →
      sourceMidpointOwner e j≠3 ∧ sourceMidpointOwner e j≠4 ∧
        sourceMidpointOwner e j≠5 ∧ sourceMidpointOwner e j≠6 := by unfold sourceMidpointIsCut; decide
  exact hall e j h

def sourceMidpointCutVertex (e : Fin 4) (v : Fin 3) : Fin 3 :=
  if e=0 then ![1,0,2] v else v

theorem sourceMidpointCutVertex_bijective (e : Fin 4) :
    Function.Bijective (sourceMidpointCutVertex e) := by
  have hinv : Function.Involutive (sourceMidpointCutVertex e) := by
    intro v
    fin_cases e <;> fin_cases v <;> rfl
  exact hinv.bijective

/-- All three vertices, with their exact original source-cell order.
The F denominator cancels only because its physical upper tangential
column is (1-epsilon)*edge. -/
theorem sourceMidpoint_cut_vertex (hp : Positive alpha p) (e j : Fin 4)
    (h : sourceMidpointIsCut e j) (v : Fin 3) :
    sourceMidpointMap alpha p e j (midpointVertices j v)=
      retainedMaterialMap alpha p (sourceMidpointOwner e j)
        (retainedMaterialVertex alpha p (sourceMidpointOwner e j) (sourceMidpointCutVertex e v)) := by
  have hd : 1-p.epsilon ≠ 0 := by linarith [hp.epsilon_lt]
  rw [sourceMidpointMap_value]
  simp only [retainedMaterialMap,sourceMidpointOwner_edge,sourceMidpointOwner_cell,
    collarCellMap_material_value]
  fin_cases e <;> fin_cases j <;> norm_num [sourceMidpointIsCut,Fin.ext_iff] at h
  all_goals ext a
  all_goals fin_cases v <;>
    simp [midpointVertices,sourceMidpointCutVertex,sourceMidpointOwner,
      retainedMaterialVertex,stripReferenceVertices,sourceCutMinusMaterial,
      sourceCutPlusMaterial,sourceMidpointShear,sourceMidpointShearConstant,
      sourceMidpointShearT,sourceMidpointShearR,midpointParentCell,collarUpperFlag,
      stripPoint,PiLp.add_apply,PiLp.smul_apply, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  all_goals try field_simp [hd]
  all_goals ring_nf

/-- For each of the four genuinely cut pieces this is the exact whole
physical triangle. No nodal data assumption occurs in the identity. -/
theorem sourceMidpoint_cut_image (hp : Positive alpha p) (e j : Fin 4)
    (h : sourceMidpointIsCut e j) :
    sourceMidpointMap alpha p e j '' RitzPk.Strip.shortCell j=
      frameTriangle alpha p (retainedFrameIndex (sourceMidpointOwner e j)) := by
  rw [midpointCell_eq_convexHull,(sourceMidpointMap alpha p e j).image_convexHull,
    ← Set.range_comp']
  have hv := funext (sourceMidpoint_cut_vertex hp e j h)
  rw [hv]
  have hr : range (fun v : Fin 3 => retainedMaterialMap alpha p (sourceMidpointOwner e j)
      (retainedMaterialVertex alpha p (sourceMidpointOwner e j) (sourceMidpointCutVertex e v)))=
      range (fun v : Fin 3 => retainedMaterialMap alpha p (sourceMidpointOwner e j)
        (retainedMaterialVertex alpha p (sourceMidpointOwner e j) v)) := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨sourceMidpointCutVertex e v,rfl⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨a,ha⟩ := (sourceMidpointCutVertex_bijective e).2 v
      exact ⟨a,by dsimp only; rw [ha]⟩
  rw [hr,Set.range_comp',← (retainedMaterialMap alpha p (sourceMidpointOwner e j)).image_convexHull]
  exact retainedMaterialCell_image hp _

theorem sourceMidpointMap_mem (hp : Positive alpha p) (e j : Fin 4)
    {x : E 2} (hx : x ∈ RitzPk.Strip.shortCell j) :
    sourceMidpointMap alpha p e j x ∈
      frameTriangle alpha p (retainedFrameIndex (sourceMidpointOwner e j)) := by
  by_cases h : sourceMidpointIsCut e j
  · rw [← sourceMidpoint_cut_image hp e j h]
    exact ⟨x,hx,rfl⟩
  · rw [sourceMidpoint_regular_map alpha p e j h]
    apply retainedMaterialMap_mem hp
    rw [retainedUncutMaterialCell _ (sourceMidpoint_regular_uncut e j h),sourceMidpointOwner_cell]
    exact midpointCell_subset j hx

theorem sourceMidpointShear_joint (w : ℝ) (e : Fin 4) (j : Fin 3) (t : ℝ) :
    sourceMidpointShear w e j.castSucc (stripPoint t (RitzPk.Strip.level j.succ.castSucc t))=
      sourceMidpointShear w e j.succ (stripPoint t (RitzPk.Strip.level j.succ.castSucc t)) := by
  fin_cases e <;> fin_cases j <;>
    simp [sourceMidpointShear,sourceMidpointShearConstant,sourceMidpointShearT,
      sourceMidpointShearR,RitzPk.Strip.level,RitzPk.Strip.levelBase,
      RitzPk.Strip.levelSlope,Matrix.cons_val_two,stripPoint] <;> ring

theorem sourceMidpointMap_joint (alpha : ℝ) (p : Parameters) (e : Fin 4)
    (j : Fin 3) (t : ℝ) :
    sourceMidpointMap alpha p e j.castSucc (stripPoint t (RitzPk.Strip.level j.succ.castSucc t))=
      sourceMidpointMap alpha p e j.succ (stripPoint t (RitzPk.Strip.level j.succ.castSucc t)) := by
  rw [sourceMidpointMap_value,sourceMidpointMap_value,sourceMidpointShear_joint]

theorem sourceMidpointShear_bottom (w : ℝ) (e : Fin 4) (t : ℝ) :
    sourceMidpointShear w e 0 (stripPoint t 0)=0 := by
  fin_cases e <;> simp [sourceMidpointShear,sourceMidpointShearConstant,
    sourceMidpointShearT,sourceMidpointShearR,stripPoint]

theorem sourceMidpointShear_top (w : ℝ) (e : Fin 4) (t : ℝ) :
    sourceMidpointShear w e 3 (stripPoint t 1)=-t := by
  fin_cases e <;> simp [sourceMidpointShear,sourceMidpointShearConstant,
    sourceMidpointShearT,sourceMidpointShearR,stripPoint]
  all_goals ring

theorem sourceMidpointMap_bottom (alpha : ℝ) (p : Parameters) (e : Fin 4) (t : ℝ) :
    sourceMidpointMap alpha p e 0 (stripPoint t 0)=
      retainedMaterialMap alpha p (trialRootOwner e) (stripPoint t 0) := by
  rw [sourceMidpointMap_value,sourceMidpointShear_bottom]
  simp only [retainedMaterialMap,retainedRootOwner_edge,retainedRootOwner_cell,
    collarCellMap_bottom]
  simp [stripPoint]

theorem sourceMidpointMap_top (alpha : ℝ) (p : Parameters) (e : Fin 4) (t : ℝ) :
    sourceMidpointMap alpha p e 3 (stripPoint t 1)=
      retainedMaterialMap alpha p (trialCentralOwner e) (stripPoint t 1) := by
  rw [sourceMidpointMap_value,sourceMidpointShear_top]
  simp only [retainedMaterialMap,retainedCentralOwner_edge,retainedCentralOwner_cell,
    collarCellMap_top]
  simp [stripPoint,sub_eq_add_neg]

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def sourceMidpointPolynomial (U : R.geometry.Gauge R.traceGeometry k) (e j : Fin 4) :
    totalDegreeSpace 2 k :=
  ⟨fun x => (U.val.val (R.frameIndex (retainedFrameIndex (sourceMidpointOwner e j)))).val
    (sourceMidpointMap alpha p e j x),
    totalDegree_comp_affine
      (U.val.val (R.frameIndex (retainedFrameIndex (sourceMidpointOwner e j)))).property
      (sourceMidpointMap alpha p e j)⟩

theorem sourceMidpointPolynomial_joint (U : R.geometry.Gauge R.traceGeometry k)
    (e : Fin 4) (j : Fin 3) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (R.sourceMidpointPolynomial U e j.castSucc).val
      (stripPoint t (RitzPk.Strip.level j.succ.castSucc t))=
    (R.sourceMidpointPolynomial U e j.succ).val
      (stripPoint t (RitzPk.Strip.level j.succ.castSucc t)) := by
  have hl := sourceMidpointMap_mem R.positive e j.castSucc (midpointJoint_mem_left j t ht)
  have hr := sourceMidpointMap_mem R.positive e j.succ (midpointJoint_mem_right j t ht)
  rw [← sourceMidpointMap_joint alpha p e j t] at hr
  change (U.val.val _).val (sourceMidpointMap alpha p e j.castSucc _)=
    (U.val.val _).val (sourceMidpointMap alpha p e j.succ _)
  rw [← sourceMidpointMap_joint alpha p e j t]
  apply U.val.property
  · rwa [R.frameCells_eq]
  · rwa [R.frameCells_eq]

def sourceMidpointDeviation (U : R.geometry.Gauge R.traceGeometry k) (e j : Fin 4) :
    totalDegreeSpace 2 k :=
  p.epsilon⁻¹ • (R.sourceMidpointPolynomial U e j-
    (materialStripBase (R.retainedRootTrace hk U e)).val (midpointParentCell j))

theorem sourceMidpointDeviation_joint (U : R.geometry.Gauge R.traceGeometry k)
    (e : Fin 4) (j : Fin 3) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (R.sourceMidpointDeviation hk U e j.castSucc).val
      (stripPoint t (RitzPk.Strip.level j.succ.castSucc t))=
    (R.sourceMidpointDeviation hk U e j.succ).val
      (stripPoint t (RitzPk.Strip.level j.succ.castSucc t)) := by
  change p.epsilon⁻¹ * ((R.sourceMidpointPolynomial U e j.castSucc).val _-
    lineValue (R.retainedRootTrace hk U e) t)=
      p.epsilon⁻¹ * ((R.sourceMidpointPolynomial U e j.succ).val _-
        lineValue (R.retainedRootTrace hk U e) t)
  rw [R.sourceMidpointPolynomial_joint U e j t ht]

theorem sourceMidpointDeviation_bottom (U : R.geometry.Gauge R.traceGeometry k)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (R.sourceMidpointDeviation hk U e 0).val (stripPoint t 0)=0 := by
  change p.epsilon⁻¹ * ((U.val.val (R.frameIndex (retainedFrameIndex (sourceMidpointOwner e 0)))).val
    (sourceMidpointMap alpha p e 0 (stripPoint t 0))-lineValue (R.retainedRootTrace hk U e) t)=0
  rw [sourceMidpointOwner_root,sourceMidpointMap_bottom]
  change p.epsilon⁻¹ * (((R.retainedMaterialRestriction k U).val (trialRootOwner e)).val
    (stripPoint t 0)-lineValue (R.retainedRootTrace hk U e) t)=0
  rw [R.retainedMaterialRestriction_root hk U e t ht,sub_self,mul_zero]

theorem sourceMidpointDeviation_top (U : R.geometry.Gauge R.traceGeometry k)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (R.sourceMidpointDeviation hk U e 3).val (stripPoint t 1)=
      lineValue (R.retainedRawCentralVelocity hk U e) t := by
  change p.epsilon⁻¹ * ((U.val.val (R.frameIndex (retainedFrameIndex (sourceMidpointOwner e 3)))).val
    (sourceMidpointMap alpha p e 3 (stripPoint t 1))-lineValue (R.retainedRootTrace hk U e) t)=_
  rw [sourceMidpointOwner_central,sourceMidpointMap_top]
  change p.epsilon⁻¹ * (((R.retainedMaterialRestriction k U).val (trialCentralOwner e)).val
    (stripPoint t 1)-lineValue (R.retainedRootTrace hk U e) t)=_
  rw [R.retainedMaterialRestriction_central hk U e t ht]
  rfl

/-- Actual complete refined competitor, constructed before invoking its
normal minimum. Every original source-cut polynomial remains present. -/
def sourceMidpointField (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) :
    RitzPk.Strip.RefinedField k where
  cell := R.sourceMidpointDeviation hk U e
  bottom := R.sourceMidpointDeviation_bottom hk U e
  joint := R.sourceMidpointDeviation_joint hk U e

theorem sourceMidpointField_top (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) :
    (R.sourceMidpointField hk U e).top=linePolynomialOf (R.retainedRawCentralVelocity hk U e) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono
  intro t ht
  rw [Set.mem_setOf_eq,RitzPk.Strip.RefinedField.top_eval,linePolynomialOf_eval]
  exact R.sourceMidpointDeviation_top hk U e t ⟨ht.1.le,ht.2.le⟩

theorem sourceMidpoint_normal_minimum (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) :
    stripPair k (R.retainedRawCentralVelocity hk U e) (R.retainedRawCentralVelocity hk U e) ≤
      RitzPk.Strip.refinedPair (R.sourceMidpointField hk U e) (R.sourceMidpointField hk U e) := by
  rw [stripPair_eq_exactPair]
  exact RitzPk.Strip.calibrated_refined_minimum hk
    (linePolynomialOf (R.retainedRawCentralVelocity hk U e))
    (linePolynomialOf_degree _) (R.sourceMidpointField hk U e) (R.sourceMidpointField_top hk U e)

end PhysicalModel
end RitzPk.Completion.Planar
