import RitzPk.Completion.Planar.CollarBoundaryMatching
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem sourceCutWeight_mem (hp : Positive alpha p) :
    RitzPk.PlanarGeometry.cutWeight alpha p.eta ∈ Ioo (0:ℝ) 1 := by
  have ha : 0 < 1-alpha := by linarith [hp.alpha_lt]
  have he : 0 < 1+p.eta := by linarith [hp.eta_pos]
  have hmul := mul_lt_mul_of_pos_right
    (show 1-alpha < 1 by linarith [hp.alpha_pos]) he
  unfold RitzPk.PlanarGeometry.cutWeight
  constructor
  · exact div_pos (mul_pos ha he) (by norm_num)
  · nlinarith [hp.eta_lt]

def sourceCutMinusMaterial (alpha : ℝ) (p : Parameters) : E 2 :=
  stripPoint (1-p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta/(1-p.epsilon)) (1/2)

def sourceCutPlusMaterial (alpha : ℝ) (p : Parameters) : E 2 :=
  stripPoint (p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta) (1/2)

theorem sourceCutMinus_material_mem (hp : Positive alpha p) (he : p.epsilon ≤ 1/4) :
    sourceCutMinusMaterial alpha p ∈ stripCell 1 := by
  have hl := sourceCutWeight_mem hp
  have hd : 0 < 1-p.epsilon := by linarith [hp.epsilon_lt]
  have hn : 0 ≤ p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta :=
    mul_nonneg hp.epsilon_pos.le hl.1.le
  have hn' : p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta ≤ p.epsilon := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hl.2.le hp.epsilon_pos.le
  have hq : p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta/(1-p.epsilon) ≤ 1/2 :=
    (div_le_iff₀ hd).mpr (by nlinarith)
  have hq0 := div_nonneg hn hd.le
  change 1-p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta/(1-p.epsilon) ≤ 1 ∧
    (1/2:ℝ) ≤ 1 ∧
    1 ≤ (1-p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta/(1-p.epsilon))+1/2
  exact ⟨by linarith,by norm_num,by linarith⟩

theorem sourceCutPlus_material_mem (hp : Positive alpha p) (he : p.epsilon ≤ 1/4) :
    sourceCutPlusMaterial alpha p ∈ stripCell 0 := by
  have hl := sourceCutWeight_mem hp
  have hn : 0 ≤ p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta :=
    mul_nonneg hp.epsilon_pos.le hl.1.le
  have hn' : p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta ≤ p.epsilon := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hl.2.le hp.epsilon_pos.le
  change 0 ≤ p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta ∧
    (0:ℝ) ≤ 1/2 ∧ p.epsilon*RitzPk.PlanarGeometry.cutWeight alpha p.eta+1/2 ≤ 1
  exact ⟨hn,by norm_num,by linarith⟩

/-- The source vertex on the F side lies in the original upper collar,
with its original diagonal. This is an equality of the physical points. -/
theorem sourceCutMinus_map (hp : Positive alpha p) :
    collarCellMap (literalCollarStart p 0) (literalCollarEdge p 0)
      (literalCollarDisplacement alpha p 0) p.epsilon 1 (sourceCutMinusMaterial alpha p)=
      ofPoint (RitzPk.PlanarGeometry.cutMinus alpha p.u p.eta p.epsilon) := by
  have hd : 1-p.epsilon ≠ 0 := by linarith [hp.epsilon_lt]
  ext a
  fin_cases a <;>
    simp [sourceCutMinusMaterial,collarCellMap,collarOrigin,collarCellLinear,
      collarColumnT,collarColumnR,planeColumns,stripPoint,literalCollarStart,
      literalCollarEdge,literalCollarDisplacement,literalCollarVertices,ofPoint,
      RitzPk.PlanarGeometry.cutMinus,RitzPk.PlanarGeometry.centralChild,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;>
    field_simp [hd] <;> ring

/-- The source vertex on the B side lies in the original lower collar. -/
theorem sourceCutPlus_map (alpha : ℝ) (p : Parameters) :
    collarCellMap (literalCollarStart p 3) (literalCollarEdge p 3)
      (literalCollarDisplacement alpha p 3) p.epsilon 0 (sourceCutPlusMaterial alpha p)=
      ofPoint (RitzPk.PlanarGeometry.cutPlus alpha p.u p.eta p.epsilon) := by
  ext a
  fin_cases a <;>
    simp [sourceCutPlusMaterial,collarCellMap,collarOrigin,collarCellLinear,
      collarColumnT,collarColumnR,planeColumns,stripPoint,literalCollarStart,
      literalCollarEdge,literalCollarDisplacement,literalCollarVertices,ofPoint,
      RitzPk.PlanarGeometry.cutPlus,RitzPk.PlanarGeometry.centralChild,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring

def retainedFrameIndex (i : Fin 10) : Fin 18 := ⟨i.val,by omega⟩
def retainedCollarEdgeIndex : Fin 10 → Fin 4 := ![1,1,0,0,0,3,3,3,2,2]
def retainedCollarCellIndex : Fin 10 → Fin 2 := ![0,1,0,1,1,0,0,1,0,1]

/-- Exact ordered preimages of all thirty retained-face vertices. The
order agrees with the original `frameFaces`, including faces 1,7,9. -/
def retainedMaterialVertex (alpha : ℝ) (p : Parameters) : Fin 10 → Fin 3 → E 2 :=
  ![![stripReferenceVertices 0 0,stripReferenceVertices 0 1,stripReferenceVertices 0 2],
    ![stripReferenceVertices 1 0,stripReferenceVertices 1 2,stripReferenceVertices 1 1],
    ![stripReferenceVertices 0 0,stripReferenceVertices 0 1,stripReferenceVertices 0 2],
    ![stripReferenceVertices 1 2,stripReferenceVertices 1 1,sourceCutMinusMaterial alpha p],
    ![stripReferenceVertices 1 1,stripReferenceVertices 1 0,sourceCutMinusMaterial alpha p],
    ![stripReferenceVertices 0 0,stripReferenceVertices 0 1,sourceCutPlusMaterial alpha p],
    ![stripReferenceVertices 0 1,stripReferenceVertices 0 2,sourceCutPlusMaterial alpha p],
    ![stripReferenceVertices 1 0,stripReferenceVertices 1 2,stripReferenceVertices 1 1],
    ![stripReferenceVertices 0 0,stripReferenceVertices 0 1,stripReferenceVertices 0 2],
    ![stripReferenceVertices 1 0,stripReferenceVertices 1 2,stripReferenceVertices 1 1]]

theorem retainedMaterialVertex_mem (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (i : Fin 10) (j : Fin 3) :
    retainedMaterialVertex alpha p i j ∈ stripCell (retainedCollarCellIndex i) := by
  fin_cases i <;> fin_cases j <;>
    simp [retainedMaterialVertex,retainedCollarCellIndex]
  all_goals first
    | exact stripReferenceVertices_mem _ _
    | exact sourceCutMinus_material_mem hp he
    | exact sourceCutPlus_material_mem hp he

theorem literalCollar_vertex_value (alpha : ℝ) (p : Parameters)
    (e : Fin 4) (i : Fin 2) (j : Fin 3) :
    collarCellMap (literalCollarStart p e) (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) p.epsilon i (stripReferenceVertices i j)=
      (if i=0 then ![
        ofPoint (RitzPk.PlanarGeometry.parent p.u (literalCollarVertices e 0)),
        ofPoint (RitzPk.PlanarGeometry.parent p.u (literalCollarVertices e 1)),
        ofPoint (RitzPk.PlanarGeometry.centralChild alpha p.u p.eta p.epsilon
          (literalCollarVertices e 0))]
      else ![
        ofPoint (RitzPk.PlanarGeometry.parent p.u (literalCollarVertices e 1)),
        ofPoint (RitzPk.PlanarGeometry.centralChild alpha p.u p.eta p.epsilon
          (literalCollarVertices e 0)),
        ofPoint (RitzPk.PlanarGeometry.centralChild alpha p.u p.eta p.epsilon
          (literalCollarVertices e 1))]) j :=
  congrFun (literalCollar_mapped_vertices alpha p e i) j

theorem retainedMaterialVertex_map (hp : Positive alpha p) (i : Fin 10) (j : Fin 3) :
    collarCellMap (literalCollarStart p (retainedCollarEdgeIndex i))
      (literalCollarEdge p (retainedCollarEdgeIndex i))
      (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)) p.epsilon
      (retainedCollarCellIndex i) (retainedMaterialVertex alpha p i j)=
      ofPoint (RitzPk.PlanarGeometry.frameVertices alpha p.u p.eta p.zeta p.epsilon
        (RitzPk.PlanarGeometry.frameFaces (retainedFrameIndex i) j)) := by
  fin_cases i <;> fin_cases j
  · exact literalCollar_vertex_value alpha p 1 0 0
  · exact literalCollar_vertex_value alpha p 1 0 1
  · exact literalCollar_vertex_value alpha p 1 0 2
  · exact literalCollar_vertex_value alpha p 1 1 0
  · exact literalCollar_vertex_value alpha p 1 1 2
  · exact literalCollar_vertex_value alpha p 1 1 1
  · exact literalCollar_vertex_value alpha p 0 0 0
  · exact literalCollar_vertex_value alpha p 0 0 1
  · exact literalCollar_vertex_value alpha p 0 0 2
  · exact literalCollar_vertex_value alpha p 0 1 2
  · exact literalCollar_vertex_value alpha p 0 1 1
  · exact sourceCutMinus_map hp
  · exact literalCollar_vertex_value alpha p 0 1 1
  · exact literalCollar_vertex_value alpha p 0 1 0
  · exact sourceCutMinus_map hp
  · exact literalCollar_vertex_value alpha p 3 0 0
  · exact literalCollar_vertex_value alpha p 3 0 1
  · exact sourceCutPlus_map alpha p
  · exact literalCollar_vertex_value alpha p 3 0 1
  · exact literalCollar_vertex_value alpha p 3 0 2
  · exact sourceCutPlus_map alpha p
  · exact literalCollar_vertex_value alpha p 3 1 0
  · exact literalCollar_vertex_value alpha p 3 1 2
  · exact literalCollar_vertex_value alpha p 3 1 1
  · exact literalCollar_vertex_value alpha p 2 0 0
  · exact literalCollar_vertex_value alpha p 2 0 1
  · exact literalCollar_vertex_value alpha p 2 0 2
  · exact literalCollar_vertex_value alpha p 2 1 0
  · exact literalCollar_vertex_value alpha p 2 1 2
  · exact literalCollar_vertex_value alpha p 2 1 1

theorem physicalCollarCell_convex (A edge D : E 2) (epsilon : ℝ) (i : Fin 2) :
    Convex ℝ (physicalCollarCell A edge D epsilon i) := by
  rw [physicalCollarCell_eq_convexHull]
  exact convex_convexHull ℝ _

theorem physicalCollarCell_isCompact (A edge D : E 2) (epsilon : ℝ) (i : Fin 2) :
    IsCompact (physicalCollarCell A edge D epsilon i) := by
  exact (stripCell_isCompact i).image
    (continuous_iff_continuousAt.mpr
      (fun x => (collarCellMap_hasFDerivAt A edge D epsilon i x).continuousAt))

/-- Actual containment of each of the original ten retained cells in
the exact physical collar cell carrying its complete polynomial. -/
theorem retainedFrameCell_subset (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (i : Fin 10) :
    frameTriangle alpha p (retainedFrameIndex i) ⊆
      physicalCollarCell (literalCollarStart p (retainedCollarEdgeIndex i))
        (literalCollarEdge p (retainedCollarEdgeIndex i))
        (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)) p.epsilon
        (retainedCollarCellIndex i) := by
  unfold frameTriangle
  apply convexHull_min _ (physicalCollarCell_convex _ _ _ _ _)
  rintro z ⟨j,rfl⟩
  exact ⟨retainedMaterialVertex alpha p i j,retainedMaterialVertex_mem hp he i j,
    retainedMaterialVertex_map hp i j⟩

/-- Restriction keeps the entire physical polynomial, including all
high-order and bubble coefficients. Global eighteen-cell matching is not
encoded in this definition. -/
def retainedCollarPolynomial (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (i : Fin 10) : totalDegreeSpace 2 k :=
  (literalPhysicalCollarTrial hk strip hp x (retainedCollarEdgeIndex i)).val
    (retainedCollarCellIndex i)

theorem retainedCollarPolynomial_cut_pairs (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) :
    retainedCollarPolynomial hk strip hp x 3=retainedCollarPolynomial hk strip hp x 4 ∧
    retainedCollarPolynomial hk strip hp x 5=retainedCollarPolynomial hk strip hp x 6 := by
  constructor <;> rfl

def literalCollarCellEnergy (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) (i : Fin 2) : ℝ :=
  ∫ y in physicalCollarCell (literalCollarStart p e) (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) p.epsilon i,
    ‖gradient ((literalPhysicalCollarTrial hk strip hp x e).val i).val y‖^2

def retainedCollarEnergy (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) : ℝ :=
  ∑ i : Fin 10, ∫ y in frameTriangle alpha p (retainedFrameIndex i),
    ‖gradient (retainedCollarPolynomial hk strip hp x i).val y‖^2

theorem literalCollarCellEnergy_nonnegative (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) (i : Fin 2) :
    0 ≤ literalCollarCellEnergy hk strip hp x e i :=
  integral_nonneg (fun y => sq_nonneg _)

theorem literalCollarCellEnergy_sum (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) :
    (∑ i : Fin 2, literalCollarCellEnergy hk strip hp x e i)=
      matchedEnergy (literalPhysicalCollarTrial hk strip hp x e)
        (literalPhysicalCollarTrial hk strip hp x e) := by
  simp only [literalCollarCellEnergy,matchedEnergy,real_inner_self_eq_norm_sq]

theorem retainedCollar_cell_energy_le (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha)
    (i : Fin 10) :
    (∫ y in frameTriangle alpha p (retainedFrameIndex i),
      ‖gradient (retainedCollarPolynomial hk strip hp x i).val y‖^2) ≤
      literalCollarCellEnergy hk strip hp x (retainedCollarEdgeIndex i)
        (retainedCollarCellIndex i) := by
  unfold retainedCollarPolynomial literalCollarCellEnergy
  apply setIntegral_mono_set
    (polynomialGradNormSq_integrableOn
      ((literalPhysicalCollarTrial hk strip hp x (retainedCollarEdgeIndex i)).val
        (retainedCollarCellIndex i)).property
      (physicalCollarCell_isCompact _ _ _ _ _))
  · exact Filter.Eventually.of_forall (fun y => sq_nonneg _)
  · exact Filter.Eventually.of_forall (fun y hy => retainedFrameCell_subset hp he i hy)

/-- Only F-upper and B-lower are repeated. This identity records the
exact multiplicity before the conservative estimate. -/
theorem retainedCollar_multiplicity (f : Fin 4 → Fin 2 → ℝ) :
    (∑ i : Fin 10, f (retainedCollarEdgeIndex i) (retainedCollarCellIndex i))=
      (∑ e : Fin 4, ∑ i : Fin 2, f e i)+f 0 1+f 3 0 := by
  simp [retainedCollarEdgeIndex,retainedCollarCellIndex,Fin.sum_univ_succ]
  ring

theorem retainedCollar_multiplicity_bound (f : Fin 4 → Fin 2 → ℝ)
    (hf : ∀ e i, 0 ≤ f e i) :
    (∑ i : Fin 10, f (retainedCollarEdgeIndex i) (retainedCollarCellIndex i)) ≤
      2*(∑ e : Fin 4, ∑ i : Fin 2, f e i) := by
  rw [retainedCollar_multiplicity]
  simp [Fin.sum_univ_succ]
  linarith [hf 0 0,hf 1 0,hf 1 1,hf 2 0,hf 2 1,hf 3 1]

theorem retainedCollarEnergy_le_twice (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha) :
    retainedCollarEnergy hk strip hp x ≤
      2*(∑ e : Fin 4, matchedEnergy (literalPhysicalCollarTrial hk strip hp x e)
        (literalPhysicalCollarTrial hk strip hp x e)) := by
  calc
    _ ≤ ∑ i : Fin 10, literalCollarCellEnergy hk strip hp x
        (retainedCollarEdgeIndex i) (retainedCollarCellIndex i) :=
      Finset.sum_le_sum (fun i _ => retainedCollar_cell_energy_le hk strip hp he x i)
    _ ≤ 2*(∑ e : Fin 4, ∑ i : Fin 2, literalCollarCellEnergy hk strip hp x e i) :=
      retainedCollar_multiplicity_bound _ (literalCollarCellEnergy_nonnegative hk strip hp x)
    _ = _ := by simp_rw [literalCollarCellEnergy_sum]

/-- A genuine finite-epsilon upper bound on the ten literal retained
cells. Receiver energy is not included. -/
theorem retainedCollarEnergy_bound (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha) :
    retainedCollarEnergy hk strip hp x ≤
      2*p.epsilon*(physicalTrialLeadingCollarCost hk p x+
        p.epsilon*literalCollarError hk strip alpha p x) := by
  have hbase := literalPhysicalCollars_energy_bound hk strip hp (by linarith : p.epsilon ≤ 1/2) x
  have htwice := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (2:ℝ) by norm_num)
  calc
    _ ≤ 2*(∑ e : Fin 4, matchedEnergy (literalPhysicalCollarTrial hk strip hp x e)
        (literalPhysicalCollarTrial hk strip hp x e)) :=
      retainedCollarEnergy_le_twice hk strip hp he x
    _ ≤ 2*(p.epsilon*(physicalTrialLeadingCollarCost hk p x+
        p.epsilon*literalCollarError hk strip alpha p x)) := htwice
    _ = _ := by ring

def normalizedRetainedCollarEnergy (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) : ℝ :=
  p.u*retainedCollarEnergy hk strip hp (shortScaleInv p.u x)

def normalizedLiteralCollarError (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) (x : PlanarState k alpha) : ℝ :=
  p.u*literalCollarError hk strip alpha p (shortScaleInv p.u x)

/-- The original short-coordinate normalization is retained exactly. -/
theorem normalizedRetainedCollarEnergy_bound (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha) :
    normalizedRetainedCollarEnergy hk strip hp x ≤
      2*p.epsilon*(normalizedPhysicalTrialLeadingCost hk p x+
        p.epsilon*normalizedLiteralCollarError hk strip alpha p x) := by
  have h := mul_le_mul_of_nonneg_left
    (retainedCollarEnergy_bound hk strip hp he (shortScaleInv p.u x)) hp.u_pos.le
  unfold normalizedRetainedCollarEnergy normalizedPhysicalTrialLeadingCost normalizedLiteralCollarError
  nlinarith [h]

/-- Doubling the already constructed leading storage absorbs the
conservative factor two at the leading algebraic stage. This does not
assert a response estimate, a receiver extension, or a finite cap. -/
theorem doubledPhysicalLeadingSupersolution_exists (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) :
    ∃ V : RealAction (PlanarState k alpha), actionSymmetric V ∧ actionPositive V ∧
      ∃ margin : ℝ, 0 < margin ∧ ∀ p : Parameters, ∀ hp : Positive alpha p,
        p.eta ≤ physicalCapEtaWindow alpha → ∀ x : PlanarState k alpha,
        2*normalizedPhysicalTrialLeadingCost hk p x+
          2*V x (physicalTrialGenerator hk alpha p.eta x) ≤ -margin*stateSq x := by
  obtain ⟨V,hVs,hVp,margin,hm,hbound⟩ := physicalLeadingSupersolution_exists hk ha ha'
  refine ⟨(2:ℝ) • V,actionSymmetric_smul V hVs 2,?_,2*margin,
    mul_pos (by norm_num) hm,?_⟩
  · intro x hx
    change 0 < 2*V x x
    exact mul_pos (by norm_num) (hVp x hx)
  · intro p hp heta x
    have h := mul_le_mul_of_nonneg_left (hbound p hp heta x) (show 0 ≤ (2:ℝ) by norm_num)
    change 2*normalizedPhysicalTrialLeadingCost hk p x+
      2*(2*V x (physicalTrialGenerator hk alpha p.eta x)) ≤ -(2*margin)*stateSq x
    nlinarith [h]

end RitzPk.Completion.Planar
