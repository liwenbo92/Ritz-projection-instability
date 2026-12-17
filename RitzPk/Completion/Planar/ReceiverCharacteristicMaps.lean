import RitzPk.Completion.Planar.ReceiverSharpLimit
import RitzPk.Completion.Planar.ReceiverSourceSolve

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverCharacteristicOwner : Fin 2 → Fin 8 := ![3,4]

def receiverCharacteristicVertex (p : Parameters) (v : Fin 8) : E 2 :=
  stripPoint ((receiverVertices p.u p.eta p.zeta v).1/p.eta)
    (receiverVertices p.u p.eta p.zeta v).2

def receiverCharacteristicLinear (alpha : ℝ) (p : Parameters) : E 2 →ₗ[ℝ] E 2 :=
  planeColumns
    (p.eta • (receiverMaterialRatio alpha p • stripPoint (-1) 1))
    (receiverMaterialRatio alpha p • stripPoint (-1) (-1))

def receiverCharacteristicPhysicalMap (alpha : ℝ) (p : Parameters) : E 2 →ᵃ[ℝ] E 2 :=
  AffineMap.const ℝ (E 2) (receiverMaterialOffset alpha p)+
    (receiverCharacteristicLinear alpha p).toAffineMap

theorem receiverCharacteristicPhysicalMap_vertex (he : p.eta ≠ 0) (v : Fin 8) :
    receiverCharacteristicPhysicalMap alpha p (receiverCharacteristicVertex p v)=
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (receiverMaterialLabel v) := by
  rw [receiverMaterialVertex_placement]
  unfold receiverCharacteristicVertex
  generalize receiverVertices p.u p.eta p.zeta v = z
  let b := receiverMaterialOffset alpha p
  let a := receiverMaterialRatio alpha p
  change b + ((z.1/p.eta) • p.eta • a • stripPoint (-1) 1 +
    z.2 • a • stripPoint (-1) (-1)) = receiverSimilarityPoint b a (stripPoint z.1 z.2)
  rw [← mul_smul, div_mul_cancel₀ _ he]
  ext i
  fin_cases i <;> norm_num [receiverSimilarityPoint,stripPoint] <;> ring

abbrev ReceiverCharacteristicPair (k : ℕ) := Fin 2 → totalDegreeSpace 2 k

def receiverCharacteristicPullback (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverFields k alpha p →ₗ[ℝ] ReceiverCharacteristicPair k where
  toFun U i := ⟨fun z => (U.val (receiverCharacteristicOwner i)).val
      (receiverCharacteristicPhysicalMap alpha p z),
    totalDegree_comp_affine (U.val (receiverCharacteristicOwner i)).property
      (receiverCharacteristicPhysicalMap alpha p)⟩
  map_add' U V := rfl
  map_smul' c U := rfl

def receiverCharacteristicLine (p : Parameters) (a b : Fin 8) : E 1 →ᵃ[ℝ] E 2 :=
  (AffineMap.lineMap (receiverCharacteristicVertex p a) (receiverCharacteristicVertex p b)).comp
    (traceCoordinate (0 : Fin 1)).toAffineMap

def receiverCharacteristicEdge (k : ℕ) (p : Parameters) (a b : Fin 8) :
    totalDegreeSpace 2 k →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun f := ⟨fun z => f.val (receiverCharacteristicLine p a b z),
    totalDegree_comp_affine f.property (receiverCharacteristicLine p a b)⟩
  map_add' f g := rfl
  map_smul' c f := rfl

/-- C->B is the complete exterior anchor; C->v is the full common edge. -/
def receiverCharacteristicOuter (k : ℕ) (p : Parameters) :
    ReceiverCharacteristicPair k →ₗ[ℝ] totalDegreeSpace 1 k :=
  (receiverCharacteristicEdge k p 2 3).comp (LinearMap.proj 0)

def receiverCharacteristicJoint (k : ℕ) (p : Parameters) :
    ReceiverCharacteristicPair k →ₗ[ℝ] totalDegreeSpace 1 k :=
  (receiverCharacteristicEdge k p 2 6).comp (LinearMap.proj 0)-
    (receiverCharacteristicEdge k p 2 6).comp (LinearMap.proj 1)

def receiverCharacteristicInner (k : ℕ) (p : Parameters) :
    ReceiverCharacteristicPair k →ₗ[ℝ] totalDegreeSpace 1 k :=
  (receiverCharacteristicEdge k p 5 6).comp (LinearMap.proj 1)

def receiverCharacteristicAnchored (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverCharacteristicPair k →ₗ[ℝ] totalDegreeSpace 1 k :=
  receiverCharacteristicInner k p-
    (lineConstantLinear k).comp ((lineEval k alpha).comp (receiverCharacteristicInner k p))

theorem receiverCharacteristicPhysicalMap_line (he : p.eta ≠ 0)
    (a b : Fin 8) (t : ℝ) :
    receiverCharacteristicPhysicalMap alpha p (receiverCharacteristicLine p a b (linePoint t))=
      AffineMap.lineMap
        (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (receiverMaterialLabel a))
        (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (receiverMaterialLabel b)) t := by
  have hline : receiverCharacteristicLine p a b (linePoint t)=
      AffineMap.lineMap (receiverCharacteristicVertex p a) (receiverCharacteristicVertex p b) t := by
    simp [receiverCharacteristicLine,traceCoordinate,linePoint]
  rw [hline,AffineMap.apply_lineMap,receiverCharacteristicPhysicalMap_vertex he,
    receiverCharacteristicPhysicalMap_vertex he]

theorem receiverCharacteristicOuter_pullback (he : p.eta ≠ 0)
    (U : ReceiverFields k alpha p) :
    receiverCharacteristicOuter k p (receiverCharacteristicPullback k alpha p U)=
      receiverExteriorTrace k alpha p U 2 := by
  apply lineValue_injective
  funext t
  change (U.val 3).val
    (receiverCharacteristicPhysicalMap alpha p (receiverCharacteristicLine p 2 3 (linePoint t)))=_
  rw [receiverCharacteristicPhysicalMap_line he,receiverExteriorTrace_value]
  congr 1
  simp only [receiverMaterialLabel,receiverSourceEdgePoint,receiverSourceVertex,
    AffineMap.lineMap_apply_module]
  rfl

theorem receiverCharacteristicInner_pullback (he : p.eta ≠ 0)
    (U : ReceiverFields k alpha p) :
    receiverCharacteristicInner k p (receiverCharacteristicPullback k alpha p U)=
      receiverInnerRawTrace k alpha p U 0 := by
  apply lineValue_injective
  funext t
  change (U.val 4).val
    (receiverCharacteristicPhysicalMap alpha p (receiverCharacteristicLine p 5 6 (linePoint t)))=_
  rw [receiverCharacteristicPhysicalMap_line he,receiverInnerRawTrace_value]
  congr 1
  simp only [receiverMaterialLabel,trialReceiverChildPoint,receiverInnerVertex,
    AffineMap.lineMap_apply_module,edgeVertices]
  rfl

/-- The entire characteristic polynomial is the original physical F
observation after the SAME single inner anchor subtraction. -/
theorem receiverCharacteristicAnchored_pullback (he : p.eta ≠ 0)
    (U : ReceiverFields k alpha p) :
    receiverCharacteristicAnchored k alpha p (receiverCharacteristicPullback k alpha p U)=
      receiverInnerAnchoredEdge k alpha p 0 U := by
  change receiverCharacteristicInner k p (receiverCharacteristicPullback k alpha p U)-
    lineConstant k (lineValue
      (receiverCharacteristicInner k p (receiverCharacteristicPullback k alpha p U)) alpha)=_
  rw [receiverCharacteristicInner_pullback he]
  rfl

/-- Matching is proved from the actual whole common physical segment,
then polynomial uniqueness extends it to every parameter on the line. -/
theorem receiverCharacteristicJoint_pullback
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (he : p.eta ≠ 0)
    (U : ReceiverFields k alpha p) :
    receiverCharacteristicJoint k p (receiverCharacteristicPullback k alpha p U)=0 := by
  apply linePolynomial_eq_of_Icc
  intro t ht
  change (U.val 3).val
      (receiverCharacteristicPhysicalMap alpha p (receiverCharacteristicLine p 2 6 (linePoint t)))-
    (U.val 4).val
      (receiverCharacteristicPhysicalMap alpha p (receiverCharacteristicLine p 2 6 (linePoint t)))=0
  rw [receiverCharacteristicPhysicalMap_line he]
  apply sub_eq_zero.mpr
  apply U.property 3 4
  all_goals
    rw [AffineMap.lineMap_apply_module]
    exact (convex_convexHull ℝ _)
      (receiverCell_vertex hsg _ (receiverMaterialLabel 2) (by decide))
      (receiverCell_vertex hsg _ (receiverMaterialLabel 6) (by decide))
      (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- Complete horizontal derivatives of both full polynomial fields. -/
def receiverCharacteristicDerivative (k : ℕ) :
    ReceiverCharacteristicPair k →ₗ[ℝ] (Fin 2 → totalDegreeSpace 2 (k-1)) where
  toFun U i := ⟨directional stripDirectionT (U i).val,
    directional_totalDegree_mem stripDirectionT (U i).property⟩
  map_add' U V := by
    funext i
    apply Subtype.ext
    exact directional_add stripDirectionT
      ((totalDegree_contDiff (U i).property).differentiable (by simp))
      ((totalDegree_contDiff (V i).property).differentiable (by simp))
  map_smul' c U := by
    funext i
    apply Subtype.ext
    exact directional_smul stripDirectionT c
      ((totalDegree_contDiff (U i).property).differentiable (by simp))

/-- Exact eta factor in the physical directional derivative, before any
energy estimate or singular limit is used. -/
theorem receiverCharacteristicDerivative_pullback (U : ReceiverFields k alpha p)
    (i : Fin 2) (z : E 2) :
    ((receiverCharacteristicDerivative k (receiverCharacteristicPullback k alpha p U) i).val z)=
      p.eta*directional (receiverMaterialRatio alpha p • stripPoint (-1) 1)
        (U.val (receiverCharacteristicOwner i)).val
        (receiverCharacteristicPhysicalMap alpha p z) := by
  let A := receiverCharacteristicPhysicalMap alpha p
  let L := (receiverCharacteristicLinear alpha p).toContinuousLinearMap
  have hA : HasFDerivAt A L z :=
    L.hasFDerivAt.const_add (receiverMaterialOffset alpha p)
  have hf := ((totalDegree_contDiff (U.val (receiverCharacteristicOwner i)).property).differentiable (by simp)) (A z)
  have h := hf.hasFDerivAt.comp z hA
  have hcol : L stripDirectionT=p.eta •
      (receiverMaterialRatio alpha p • stripPoint (-1) 1) := by
    ext a
    fin_cases a <;> simp [L,receiverCharacteristicLinear,planeColumns,
      stripDirectionT,stripPoint]
  change fderiv ℝ ((U.val (receiverCharacteristicOwner i)).val ∘ A) z stripDirectionT=_
  rw [h.fderiv]
  change fderiv ℝ (U.val (receiverCharacteristicOwner i)).val (A z) (L stripDirectionT)=_
  rw [hcol,map_smul]
  rfl

def receiverCharacteristicDatumAffine (alpha : ℝ) (p : Parameters) : E 2 →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (E 2) (p.eta*(1+p.eta)/(2+p.eta)-p.eta*alpha)+
    ((p.eta/(2+p.eta)) • traceCoordinate (1 : Fin 2)).toAffineMap

def receiverCharacteristicDatum (hk : 0 < k) (alpha : ℝ) (p : Parameters) :
    totalDegreeSpace 2 k :=
  ⟨receiverCharacteristicDatumAffine alpha p,totalDegreeSpace_mono (by omega : 1 ≤ k)
    (affineMap_mem_totalDegree_one (receiverCharacteristicDatumAffine alpha p))⟩

theorem receiverCharacteristicDatum_value (hk : 0 < k) (z : E 2) :
    (receiverCharacteristicDatum hk alpha p).val z=
      receiverLeftTrialValue p.eta (z 1)-p.eta*alpha := by
  change p.eta*(1+p.eta)/(2+p.eta)-p.eta*alpha+(p.eta/(2+p.eta))*z 1=_
  unfold receiverLeftTrialValue
  ring

private theorem characteristicLineY (p : Parameters) (a b : Fin 8) (t : ℝ) :
    receiverCharacteristicLine p a b (linePoint t) 1 =
      (1-t)*(receiverVertices p.u p.eta p.zeta a).2 +
      t*(receiverVertices p.u p.eta p.zeta b).2 := by
  change AffineMap.lineMap (receiverCharacteristicVertex p a)
    (receiverCharacteristicVertex p b) t 1 = _
  rw [AffineMap.lineMap_apply_module]
  rfl

theorem receiverCharacteristicDatum_outer (hk : 0 < k) (he : 2+p.eta ≠ 0) :
    receiverCharacteristicOuter k p (fun _ => receiverCharacteristicDatum hk alpha p)=
      p.eta • lineEndpointAffine hk (1-alpha) (1/2-alpha) := by
  apply lineValue_injective
  funext t
  change (receiverCharacteristicDatum hk alpha p).val
    (receiverCharacteristicLine p 2 3 (linePoint t))=_
  rw [receiverCharacteristicDatum_value]
  rw [characteristicLineY]
  change receiverLeftTrialValue p.eta ((1-t)*1+t*(-p.eta/2))-p.eta*alpha =
    p.eta * ((1-alpha)+((1/2-alpha)-(1-alpha))*t)
  unfold receiverLeftTrialValue
  field_simp [he]
  ring

/-- Exact whole anchored F polynomial of phi_eta on the actual child.
This is the small affine target left after the derivative error is removed. -/
theorem receiverCharacteristicDatum_anchored (hk : 0 < k) (he : 2+p.eta ≠ 0) :
    receiverCharacteristicAnchored k alpha p (fun _ => receiverCharacteristicDatum hk alpha p)=
      (p.eta*(1-p.zeta)*(1-2*p.eta)*p.u/(2+p.eta)) •
        lineEndpointAffine hk alpha (alpha-1) := by
  apply lineValue_injective
  funext t
  change (receiverCharacteristicDatum hk alpha p).val
      (receiverCharacteristicLine p 5 6 (linePoint t))-
    (receiverCharacteristicDatum hk alpha p).val
      (receiverCharacteristicLine p 5 6 (linePoint alpha))=_
  rw [receiverCharacteristicDatum_value,receiverCharacteristicDatum_value]
  rw [characteristicLineY,characteristicLineY]
  let y (i : Fin 4) := (receiverChild p.u p.eta p.zeta i).2
  change receiverLeftTrialValue p.eta ((1-t)*y 1+t*y 2)-p.eta*alpha-
      (receiverLeftTrialValue p.eta ((1-alpha)*y 1+alpha*y 2)-p.eta*alpha) =
    (p.eta*(1-p.zeta)*(1-2*p.eta)*p.u/(2+p.eta)) * (alpha+((alpha-1)-alpha)*t)
  simp only [receiverLeftTrialValue,y,receiverChild,receiverUnshrunk,parent_coord1,parent_coord2,
    Prod.snd_add,point_smul_snd]
  field_simp [he]
  ring

/-- The actual subtracted exterior datum is independent of the stretched
horizontal coordinate; subtracting it changes no horizontal derivative. -/
theorem receiverCharacteristicDatum_horizontal_zero (hk : 0 < k) :
    directional stripDirectionT (receiverCharacteristicDatum hk alpha p).val=0 := by
  let L : E 2 →L[ℝ] ℝ := (p.eta/(2+p.eta)) •
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1
  funext z
  have h : HasFDerivAt (receiverCharacteristicDatum hk alpha p).val L z :=
    L.hasFDerivAt.const_add (p.eta*(1+p.eta)/(2+p.eta)-p.eta*alpha)
  change fderiv ℝ (receiverCharacteristicDatum hk alpha p).val z stripDirectionT=0
  rw [h.fderiv]
  simp [L,stripDirectionT,stripPoint]

/-- The literal stretched domains for the two derivative integrals. -/
def receiverCharacteristicTriangle (p : Parameters) (i : Fin 2) : Set (E 2) :=
  convexHull ℝ (range (fun j : Fin 3 => receiverCharacteristicVertex p
    (receiverFaces (receiverCharacteristicOwner i) j)))

theorem receiverCharacteristicTriangle_image (he : p.eta ≠ 0) (i : Fin 2) :
    receiverCharacteristicPhysicalMap alpha p '' receiverCharacteristicTriangle p i=
      frameTriangle alpha p (receiverFrameIndex (receiverCharacteristicOwner i)) := by
  have hv (j : Fin 3) : receiverCharacteristicPhysicalMap alpha p
      (receiverCharacteristicVertex p (receiverFaces (receiverCharacteristicOwner i) j))=
      ofPoint (frameVertices alpha p.u p.eta p.zeta p.epsilon
        (frameFaces (receiverFrameIndex (receiverCharacteristicOwner i)) j)) := by
    rw [receiverCharacteristicPhysicalMap_vertex he,← receiverMaterialLabel_face]
    rfl
  unfold receiverCharacteristicTriangle frameTriangle
  rw [AffineMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨x,⟨j,rfl⟩,rfl⟩
    exact ⟨j,(hv j).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,mem_range_self j,hv j⟩

/-- C,B,v,r ordering for the characteristic two-cell limiting geometry. -/
def receiverCharacteristicLocalVertex : Fin 4 → Fin 8 := ![2,3,6,5]

def receiverCharacteristicFaces : Fin 2 → Fin 3 → Fin 4 := ![![0,1,2],![0,2,3]]

/-- The cancelled X coordinate is common to child r and v. No division
by eta remains, so the same actual stretched vertices extend to eta=tau=0. -/
def receiverCharacteristicExtendedVertex (u : ℝ) (t : ℝ × ℝ) : Fin 4 → E 2 :=
  ![stripPoint 2 1,stripPoint (1/2) (-t.1/2),
    stripPoint (11/4+t.2*(1-2*t.1)*(1+u)/4)
      (receiverChild u t.1 (t.1*t.2) 2).2,
    stripPoint (11/4+t.2*(1-2*t.1)*(1+u)/4)
      (receiverChild u t.1 (t.1*t.2) 1).2]

theorem receiverCharacteristicVertex_chart (u eta tau : ℝ) (he : eta ≠ 0) (v : Fin 4) :
    receiverCharacteristicVertex (receiverSharpLimitParameters u (eta,tau))
      (receiverCharacteristicLocalVertex v)=receiverCharacteristicExtendedVertex u (eta,tau) v := by
  have hx (i : Fin 4) (h : (parent u i).1=0) :
      (receiverChild u eta (eta*tau) i).1 / eta =
        11/4+tau*(1-2*eta)*(1+u)/4 := by
    simp only [receiverChild,receiverUnshrunk,receiverCentroid_formula,
      Prod.fst_add,point_smul_fst,h]
    field_simp [he]
    ring
  fin_cases v
  · change stripPoint (2*eta/eta) 1 = stripPoint 2 1
    rw [mul_div_cancel_right₀ _ he]
  · change stripPoint (eta/2/eta) (-eta/2) = stripPoint (1/2) (-eta/2)
    congr 1
    field_simp [he]
  · exact congrArg (fun x => stripPoint x (receiverChild u eta (eta*tau) 2).2)
      (hx 2 rfl)
  · exact congrArg (fun x => stripPoint x (receiverChild u eta (eta*tau) 1).2)
      (hx 1 rfl)

theorem receiverCharacteristicExtendedVertex_continuous (u : ℝ) (v : Fin 4) (a : Fin 2) :
    Continuous (fun t : ℝ × ℝ => receiverCharacteristicExtendedVertex u t v a) := by
  fin_cases v <;> fin_cases a <;>
    norm_num [receiverCharacteristicExtendedVertex,receiverChild,receiverCentroid_formula,
      receiverUnshrunk,parent,s,stripPoint,Fin.sum_univ_succ] <;> fun_prop

theorem receiverCharacteristicExtendedVertex_zero (u : ℝ) (v : Fin 4) :
    receiverCharacteristicExtendedVertex u (0,0) v=
      ![stripPoint 2 1,stripPoint (1/2) 0,
        stripPoint (11/4) (s u),stripPoint (11/4) (s u+u)] v := by
  fin_cases v
  · rfl
  · change stripPoint (1/2) (-0/2) = stripPoint (1/2) 0
    norm_num
  · change stripPoint (11/4+0*(1-2*0)*(1+u)/4) (receiverChild u 0 (0*0) 2).2 =
      stripPoint (11/4) (s u)
    simp [receiverChild,receiverUnshrunk,parent_coord2]
  · change stripPoint (11/4+0*(1-2*0)*(1+u)/4) (receiverChild u 0 (0*0) 1).2 =
      stripPoint (11/4) (s u+u)
    simp [receiverChild,receiverUnshrunk,parent_coord1]

/-- Both limiting derivative domains are genuine nondegenerate triangles
for every fixed positive u. They are not inferred from a collapsing
physical-area bound. -/
theorem receiverCharacteristic_limit_determinants (u : ℝ) :
    planeCross
      (receiverCharacteristicExtendedVertex u (0,0) 1-
        receiverCharacteristicExtendedVertex u (0,0) 0)
      (receiverCharacteristicExtendedVertex u (0,0) 2-
        receiverCharacteristicExtendedVertex u (0,0) 0)=(7+2*u)/4 ∧
    planeCross
      (receiverCharacteristicExtendedVertex u (0,0) 2-
        receiverCharacteristicExtendedVertex u (0,0) 0)
      (receiverCharacteristicExtendedVertex u (0,0) 3-
        receiverCharacteristicExtendedVertex u (0,0) 0)=3*u/4 := by
  simp only [receiverCharacteristicExtendedVertex_zero]
  change planeCross (stripPoint (1/2) 0-stripPoint 2 1)
    (stripPoint (11/4) (s u)-stripPoint 2 1) = _ ∧
    planeCross (stripPoint (11/4) (s u)-stripPoint 2 1)
      (stripPoint (11/4) (s u+u)-stripPoint 2 1) = _
  constructor <;> simp only [planeCross,PiLp.sub_apply,receiverStripPoint_x,receiverStripPoint_y,s] <;> ring

/-- The outer and common edges both retain a nonzero Y span at the
limiting geometry. These are the exact anchors needed to kill the
horizontal-derivative kernel on both complete polynomial cells. -/
theorem receiverCharacteristic_limit_anchor_spans {u : ℝ} (hu : 0 < u) (hu' : u < 1/8) :
    receiverCharacteristicExtendedVertex u (0,0) 1 1-
      receiverCharacteristicExtendedVertex u (0,0) 0 1 = -1 ∧
    receiverCharacteristicExtendedVertex u (0,0) 2 1 ≠
      receiverCharacteristicExtendedVertex u (0,0) 0 1 := by
  simp only [receiverCharacteristicExtendedVertex_zero]
  change (0:ℝ)-1 = -1 ∧ s u ≠ 1
  unfold s
  constructor <;> linarith

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def receiverCharacteristicSourceError
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) : ReceiverCharacteristicPair k :=
  receiverCharacteristicPullback k alpha p
    (R.receiverRestriction k (R.sourceReceiverField hk hsg))-
      fun _ => receiverCharacteristicDatum hk alpha p

theorem receiverCharacteristicSourceError_outer
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverCharacteristicOuter k p (R.receiverCharacteristicSourceError hk hsg)=0 := by
  rw [receiverCharacteristicSourceError,map_sub,
    receiverCharacteristicOuter_pullback R.positive.eta_pos.ne',
    R.sourceReceiverField_projection hk hsg,receiverFibreProjection_trace,map_smul]
  change p.eta • receiverExteriorTrace k alpha p
    (R.receiverRestriction k (R.receiverSourceTrial hk hsg)) 2-
      receiverCharacteristicOuter k p (fun _ => receiverCharacteristicDatum hk alpha p)=0
  rw [R.receiverSourceTrial_exterior hk hsg,
    receiverCharacteristicDatum_outer hk (by linarith [R.positive.eta_pos])]
  simp [receiverSourceCornerValue]

theorem receiverCharacteristicSourceError_joint
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverCharacteristicJoint k p (R.receiverCharacteristicSourceError hk hsg)=0 := by
  rw [receiverCharacteristicSourceError,map_sub,
    receiverCharacteristicJoint_pullback hsg R.positive.eta_pos.ne']
  simp [receiverCharacteristicJoint]

/-- Full derivative equality for the concrete minimizing-field error.
The only subtraction is the actual exterior affine datum, whose
horizontal derivative is zero on both cells. -/
theorem receiverCharacteristicSourceError_derivative
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverCharacteristicDerivative k (R.receiverCharacteristicSourceError hk hsg)=
      receiverCharacteristicDerivative k (receiverCharacteristicPullback k alpha p
        (R.receiverRestriction k (R.sourceReceiverField hk hsg))) := by
  rw [receiverCharacteristicSourceError,map_sub]
  have hz : receiverCharacteristicDerivative k
      (fun _ => receiverCharacteristicDatum hk alpha p)=0 := by
    funext i
    apply Subtype.ext
    exact receiverCharacteristicDatum_horizontal_zero hk
  rw [hz,sub_zero]

/-- Exact decomposition of the actual complete normalized F observation
into the two-cell error observation and the explicitly computed affine
phi target. It is not a convergence assertion for the error. -/
theorem sourceReceiver_characteristic_decomposition
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    (R.sourceReceiverState hk hsg).1.val=
      receiverCharacteristicAnchored k alpha p (R.receiverCharacteristicSourceError hk hsg)+
        (p.eta*(1-p.zeta)*(1-2*p.eta)*p.u/(2+p.eta)) •
          lineEndpointAffine hk alpha (alpha-1) := by
  change (R.normalizedReceiverTrace hk (R.sourceReceiverField hk hsg)).1.val=_
  have htrace (U : R.geometry.Gauge R.traceGeometry k) :
      (R.normalizedReceiverTrace hk U).1.val =
        receiverInnerAnchoredEdge k alpha p 0 (R.receiverRestriction k U) := by
    change ((physicalCoordinates R hk).equiv
      ((R.response k hk).child (R.childIndex 1) U)).1.val = _
    rw [← R.receiverRestriction_innerState hk hsg]
    rfl
  rw [htrace,← receiverCharacteristicAnchored_pullback R.positive.eta_pos.ne']
  rw [receiverCharacteristicSourceError,map_sub,
    receiverCharacteristicDatum_anchored hk (by linarith [R.positive.eta_pos])]
  abel

end PhysicalModel
end RitzPk.Completion.Planar
