import RitzPk.Completion.Planar.ReceiverCharacteristicEnergy

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverContactWidth (p : Parameters) : ℝ := p.zeta*p.u*(1-2*p.eta)/4

theorem receiverContactWidth_pos (hp : Positive alpha p) : 0 < receiverContactWidth p := by
  unfold receiverContactWidth
  exact div_pos (mul_pos (mul_pos hp.zeta_pos hp.u_pos) (by linarith [hp.eta_lt])) (by norm_num)

def receiverContactOwner : Fin 2 → Fin 8 := ![7,6]
def receiverContactLocalVertex : Fin 4 → Fin 8 := ![0,1,4,7]

def receiverContactVertex (p : Parameters) (v : Fin 8) : E 2 :=
  stripPoint (((receiverVertices p.u p.eta p.zeta v).1+
    3*(receiverVertices p.u p.eta p.zeta v).2-1)/receiverContactWidth p)
    (3*(receiverVertices p.u p.eta p.zeta v).1-(receiverVertices p.u p.eta p.zeta v).2)

def receiverContactActualVertex (p : Parameters) : Fin 4 → E 2 :=
  fun v => receiverContactVertex p (receiverContactLocalVertex v)

def receiverContactOffset (alpha : ℝ) (p : Parameters) : E 2 :=
  receiverMaterialOffset alpha p+(receiverMaterialRatio alpha p/5) • stripPoint (-2) (-1)

def receiverContactLinear (alpha : ℝ) (p : Parameters) : E 2 →ₗ[ℝ] E 2 :=
  planeColumns
    ((receiverMaterialRatio alpha p*receiverContactWidth p/5) • stripPoint (-2) (-1))
    ((receiverMaterialRatio alpha p/5) • stripPoint (-1) 2)

def receiverContactPhysicalMap (alpha : ℝ) (p : Parameters) : E 2 →ᵃ[ℝ] E 2 :=
  AffineMap.const ℝ (E 2) (receiverContactOffset alpha p)+
    (receiverContactLinear alpha p).toAffineMap

theorem receiverContactPhysicalMap_vertex (hD : receiverContactWidth p ≠ 0) (v : Fin 8) :
    receiverContactPhysicalMap alpha p (receiverContactVertex p v)=
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (receiverMaterialLabel v) := by
  rw [receiverMaterialVertex_placement]
  unfold receiverContactVertex
  generalize receiverVertices p.u p.eta p.zeta v = z
  let b := receiverMaterialOffset alpha p
  let a := receiverMaterialRatio alpha p
  let d := receiverContactWidth p
  have hd : d ≠ 0 := hD
  change b + (a/5) • stripPoint (-2) (-1) +
    (((z.1+3*z.2-1)/d) • (a*d/5) • stripPoint (-2) (-1) +
      (3*z.1-z.2) • (a/5) • stripPoint (-1) 2) =
    receiverSimilarityPoint b a (stripPoint z.1 z.2)
  ext i
  fin_cases i <;> norm_num [receiverSimilarityPoint,stripPoint] <;>
    field_simp [hd] <;> ring

def receiverContactPullback (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverFields k alpha p →ₗ[ℝ] ReceiverCharacteristicPair k where
  toFun U i := ⟨fun z => (U.val (receiverContactOwner i)).val (receiverContactPhysicalMap alpha p z),
    totalDegree_comp_affine (U.val (receiverContactOwner i)).property (receiverContactPhysicalMap alpha p)⟩
  map_add' U V := rfl
  map_smul' c U := rfl

def receiverContactLine (p : Parameters) (a b : Fin 8) : E 1 →ᵃ[ℝ] E 2 :=
  (AffineMap.lineMap (receiverContactVertex p a) (receiverContactVertex p b)).comp
    (traceCoordinate (0 : Fin 1)).toAffineMap

theorem receiverContactPhysicalMap_line (hD : receiverContactWidth p ≠ 0)
    (a b : Fin 8) (t : ℝ) :
    receiverContactPhysicalMap alpha p (receiverContactLine p a b (linePoint t))=
      AffineMap.lineMap
        (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (receiverMaterialLabel a))
        (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (receiverMaterialLabel b)) t := by
  have he : receiverContactLine p a b (linePoint t)=
      AffineMap.lineMap (receiverContactVertex p a) (receiverContactVertex p b) t := by
    simp [receiverContactLine,traceCoordinate,linePoint]
  rw [he,AffineMap.apply_lineMap,receiverContactPhysicalMap_vertex hD,
    receiverContactPhysicalMap_vertex hD]

theorem receiverContactOuter_pullback (hD : receiverContactWidth p ≠ 0)
    (U : ReceiverFields k alpha p) :
    receiverTwoCellOuter k (receiverContactActualVertex p) (receiverContactPullback k alpha p U)=
      receiverExteriorTrace k alpha p U 0 := by
  apply lineValue_injective
  funext t
  change (U.val 7).val
    (receiverContactPhysicalMap alpha p (receiverContactLine p 0 1 (linePoint t)))=_
  rw [receiverContactPhysicalMap_line hD,receiverExteriorTrace_value]
  congr 1
  simp only [receiverMaterialLabel,receiverSourceEdgePoint,receiverSourceVertex,
    AffineMap.lineMap_apply_module]
  rfl

theorem receiverContactInner_pullback (hD : receiverContactWidth p ≠ 0)
    (U : ReceiverFields k alpha p) :
    receiverTwoCellInner k (receiverContactActualVertex p) (receiverContactPullback k alpha p U)=
      receiverInnerRawTrace k alpha p U 2 := by
  apply lineValue_injective
  funext t
  change (U.val 6).val
    (receiverContactPhysicalMap alpha p (receiverContactLine p 7 4 (linePoint t)))=_
  rw [receiverContactPhysicalMap_line hD,receiverInnerRawTrace_value]
  congr 1
  simp only [receiverMaterialLabel,trialReceiverChildPoint,receiverInnerVertex,
    AffineMap.lineMap_apply_module,edgeVertices]
  rfl

theorem receiverContactJoint_pullback
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (hD : receiverContactWidth p ≠ 0)
    (U : ReceiverFields k alpha p) :
    receiverTwoCellJoint k (receiverContactActualVertex p) (receiverContactPullback k alpha p U)=0 := by
  apply linePolynomial_eq_of_Icc
  intro t ht
  change (U.val 7).val
      (receiverContactPhysicalMap alpha p (receiverContactLine p 0 4 (linePoint t)))-
    (U.val 6).val
      (receiverContactPhysicalMap alpha p (receiverContactLine p 0 4 (linePoint t)))=0
  rw [receiverContactPhysicalMap_line hD]
  apply sub_eq_zero.mpr
  apply U.property 7 6
  all_goals
    rw [AffineMap.lineMap_apply_module]
    exact (convex_convexHull ℝ _)
      (receiverCell_vertex hsg _ (receiverMaterialLabel 0) (by decide))
      (receiverCell_vertex hsg _ (receiverMaterialLabel 4) (by decide))
      (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem receiverContactDerivative_pullback (U : ReceiverFields k alpha p)
    (i : Fin 2) (z : E 2) :
    directional stripDirectionT (receiverContactPullback k alpha p U i).val z=
      (receiverMaterialRatio alpha p*receiverContactWidth p/5)*
        directional (stripPoint (-2) (-1)) (U.val (receiverContactOwner i)).val
          (receiverContactPhysicalMap alpha p z) := by
  let A := receiverContactPhysicalMap alpha p
  let L := (receiverContactLinear alpha p).toContinuousLinearMap
  have hA : HasFDerivAt A L z := L.hasFDerivAt.const_add (receiverContactOffset alpha p)
  have hf := ((totalDegree_contDiff (U.val (receiverContactOwner i)).property).differentiable (by simp)) (A z)
  have hcol : L stripDirectionT=
      (receiverMaterialRatio alpha p*receiverContactWidth p/5) • stripPoint (-2) (-1) := by
    ext a
    fin_cases a <;> simp [L,receiverContactLinear,planeColumns,stripDirectionT,stripPoint]
  change fderiv ℝ ((U.val (receiverContactOwner i)).val ∘ A) z stripDirectionT=_
  rw [(hf.hasFDerivAt.comp z hA).fderiv]
  change fderiv ℝ (U.val (receiverContactOwner i)).val (A z) (L stripDirectionT)=_
  rw [hcol,map_smul]
  rfl

def receiverContactDatumAffine (alpha : ℝ) (p : Parameters) : E 2 →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (E 2) (-(3/10)-p.eta*alpha)+
    ((1/10 : ℝ) • traceCoordinate (1 : Fin 2)).toAffineMap

def receiverContactDatum (hk : 0 < k) (alpha : ℝ) (p : Parameters) : totalDegreeSpace 2 k :=
  ⟨receiverContactDatumAffine alpha p,totalDegreeSpace_mono (by omega : 1 ≤ k)
    (affineMap_mem_totalDegree_one (receiverContactDatumAffine alpha p))⟩

theorem receiverContactDatum_value (hk : 0 < k) (z : E 2) :
    (receiverContactDatum hk alpha p).val z=(z 1-3)/10-p.eta*alpha := by
  change -(3/10)-p.eta*alpha+(1/10 : ℝ)*z 1=_
  ring

private theorem contactLineY (p : Parameters) (a b : Fin 8) (t : ℝ) :
    receiverContactLine p a b (linePoint t) 1 =
      (1-t)*(3*(receiverVertices p.u p.eta p.zeta a).1-(receiverVertices p.u p.eta p.zeta a).2) +
      t*(3*(receiverVertices p.u p.eta p.zeta b).1-(receiverVertices p.u p.eta p.zeta b).2) := by
  change AffineMap.lineMap (receiverContactVertex p a) (receiverContactVertex p b) t 1 = _
  rw [AffineMap.lineMap_apply_module]
  rfl

theorem receiverContactDatum_outer (hk : 0 < k) :
    receiverTwoCellOuter k (receiverContactActualVertex p)
      (fun _ => receiverContactDatum hk alpha p)=
      p.eta • lineEndpointAffine hk (-alpha) (1/2-alpha) := by
  apply lineValue_injective
  funext t
  change (receiverContactDatum hk alpha p).val (receiverContactLine p 0 1 (linePoint t))=_
  rw [receiverContactDatum_value]
  rw [contactLineY]
  change ((1-t)*(3*1-0)+t*(3*(1+3*p.eta/2)-(-p.eta/2))-3)/10-p.eta*alpha =
    p.eta * (-alpha + ((1/2-alpha)-(-alpha))*t)
  ring

theorem receiverContactDatum_horizontal_zero (hk : 0 < k) :
    directional stripDirectionT (receiverContactDatum hk alpha p).val=0 := by
  let L : E 2 →L[ℝ] ℝ := (1/10 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1
  funext z
  have h : HasFDerivAt (receiverContactDatum hk alpha p).val L z :=
    L.hasFDerivAt.const_add (-(3/10)-p.eta*alpha)
  change fderiv ℝ (receiverContactDatum hk alpha p).val z stripDirectionT=0
  rw [h.fderiv]
  simp [L,stripDirectionT,stripPoint]

/-- Exact target bias before the zeta choice. The eta term survives at
zeta=0 and is not claimed to disappear by shrinking the contact width.
The -eta*alpha term is the original outer gauge subtraction. -/
theorem receiverContactDatum_inner_bias (hk : 0 < k) (t : ℝ) :
    lineValue (receiverTwoCellInner k (receiverContactActualVertex p)
      (fun _ => receiverContactDatum hk alpha p)) t=
      (p.u+(1-p.u)*t-1)/3+
        p.eta*(11/12-2*(p.u+(1-p.u)*t)/3-alpha)+
        p.zeta*(1-2*p.eta)*(10+9*p.u-40*(p.u+(1-p.u)*t))/120 := by
  change (receiverContactDatum hk alpha p).val (receiverContactLine p 7 4 (linePoint t))=_
  rw [receiverContactDatum_value]
  rw [contactLineY]
  let y (i : Fin 4) :=
    3*(receiverChild p.u p.eta p.zeta i).1-(receiverChild p.u p.eta p.zeta i).2
  change ((1-t)*y 3+t*y 0-3)/10-p.eta*alpha = _
  simp only [y,receiverChild,receiverCentroid_formula,receiverUnshrunk,parent_coord0,parent_coord3,
    s,Prod.snd_add,Prod.fst_add,point_smul_fst,point_smul_snd]
  ring

def receiverContactExtendedVertex (u eta zeta : ℝ) : Fin 4 → E 2 :=
  ![stripPoint 0 3,stripPoint 0 (3+5*eta),
    stripPoint 1 (3*(receiverChild u eta zeta 0).1-(receiverChild u eta zeta 0).2),
    stripPoint 1 (3*(receiverChild u eta zeta 3).1-(receiverChild u eta zeta 3).2)]

theorem receiverContactActualVertex_extended (hD : receiverContactWidth p ≠ 0) :
    receiverContactActualVertex p=receiverContactExtendedVertex p.u p.eta p.zeta := by
  have hx (i : Fin 4) (hi : (parent p.u i).1+3*(parent p.u i).2=1) :
      ((receiverChild p.u p.eta p.zeta i).1+
        3*(receiverChild p.u p.eta p.zeta i).2-1)/receiverContactWidth p = 1 := by
    apply (div_eq_one_iff_eq hD).mpr
    simp only [receiverChild,receiverUnshrunk,receiverCentroid_formula,
      receiverContactWidth,Prod.fst_add,Prod.snd_add,point_smul_fst,point_smul_snd]
    linear_combination (1-p.zeta)*(1-2*p.eta)*hi
  funext v
  fin_cases v
  · change stripPoint ((1+3*0-1)/receiverContactWidth p) (3*1-0) = stripPoint 0 3
    norm_num
  · change stripPoint (((1+3*p.eta/2)+3*(-p.eta/2)-1)/receiverContactWidth p)
      (3*(1+3*p.eta/2)-(-p.eta/2)) = stripPoint 0 (3+5*p.eta)
    congr 1
    · rw [div_eq_zero_iff]
      exact Or.inl (by ring)
    · ring
  · exact congrArg (fun x => stripPoint x (3*(receiverChild p.u p.eta p.zeta 0).1-
        (receiverChild p.u p.eta p.zeta 0).2)) (hx 0 (by rw [parent_coord0]; norm_num))
  · exact congrArg (fun x => stripPoint x (3*(receiverChild p.u p.eta p.zeta 3).1-
        (receiverChild p.u p.eta p.zeta 3).2)) (hx 3 (by simp only [parent_coord3,s]; ring))

theorem receiverContactExtendedVertex_continuous (u eta : ℝ) (v : Fin 4) (a : Fin 2) :
    Continuous (fun zeta : ℝ => receiverContactExtendedVertex u eta zeta v a) := by
  fin_cases v <;> fin_cases a <;>
    norm_num [receiverContactExtendedVertex,receiverChild,receiverCentroid_formula,receiverUnshrunk,
      parent,s,stripPoint,Fin.sum_univ_succ] <;> fun_prop

theorem receiverContact_limit_geometry (u eta : ℝ) :
    receiverTwoCellDet (receiverContactExtendedVertex u eta 0) 0 = -5*eta ∧
    receiverTwoCellDet (receiverContactExtendedVertex u eta 0) 1 =
      -(10/3)*(1-2*eta)*(1-u) ∧
    receiverContactExtendedVertex u eta 0 1 1-receiverContactExtendedVertex u eta 0 0 1=5*eta ∧
    receiverContactExtendedVertex u eta 0 2 1-receiverContactExtendedVertex u eta 0 0 1=5*eta/2 := by
  let y (i : Fin 4) := 3*(receiverChild u eta 0 i).1-(receiverChild u eta 0 i).2
  change planeCross (stripPoint 0 (3+5*eta)-stripPoint 0 3)
    (stripPoint 1 (y 0)-stripPoint 0 3) = _ ∧
    planeCross (stripPoint 1 (y 0)-stripPoint 0 3)
      (stripPoint 1 (y 3)-stripPoint 0 3) = _ ∧
    (3+5*eta)-3 = 5*eta ∧ y 0-3 = 5*eta/2
  simp only [planeCross,PiLp.sub_apply,receiverStripPoint_x,receiverStripPoint_y,
    y,receiverChild,receiverUnshrunk,parent_coord0,parent_coord3,
    s,Prod.snd_add,Prod.fst_add,point_smul_fst,point_smul_snd]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem receiverContactActualVertex_face (i : Fin 2) (j : Fin 3) :
    receiverTwoCellVertex (receiverContactActualVertex p) i j=
      receiverContactVertex p (receiverFaces (receiverContactOwner i) j) := by
  fin_cases i <;> fin_cases j <;> rfl

def receiverContactTriangle (p : Parameters) (i : Fin 2) : Set (E 2) :=
  realTriangle (receiverTwoCellVertex (receiverContactActualVertex p) i)

theorem receiverContactTriangle_image (hD : receiverContactWidth p ≠ 0) (i : Fin 2) :
    receiverContactPhysicalMap alpha p '' receiverContactTriangle p i=
      frameTriangle alpha p (receiverFrameIndex (receiverContactOwner i)) := by
  have hv (j : Fin 3) : receiverContactPhysicalMap alpha p
      (receiverTwoCellVertex (receiverContactActualVertex p) i j)=
      ofPoint (frameVertices alpha p.u p.eta p.zeta p.epsilon
        (frameFaces (receiverFrameIndex (receiverContactOwner i)) j)) := by
    rw [receiverContactActualVertex_face,receiverContactPhysicalMap_vertex hD,
      ← receiverMaterialLabel_face]
    rfl
  unfold receiverContactTriangle realTriangle frameTriangle
  rw [AffineMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨x,⟨j,rfl⟩,rfl⟩
    exact ⟨j,(hv j).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,mem_range_self j,hv j⟩

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def receiverContactSourceError (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ReceiverCharacteristicPair k :=
  receiverContactPullback k alpha p (R.receiverRestriction k (R.sourceReceiverField hk hsg))-
    fun _ => receiverContactDatum hk alpha p

theorem receiverContactSourceError_outer (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverTwoCellOuter k (receiverContactActualVertex p) (R.receiverContactSourceError hk hsg)=0 := by
  rw [receiverContactSourceError,map_sub,receiverContactOuter_pullback (receiverContactWidth_pos R.positive).ne',
    R.sourceReceiverField_projection hk hsg,receiverFibreProjection_trace,map_smul]
  change p.eta • receiverExteriorTrace k alpha p
    (R.receiverRestriction k (R.receiverSourceTrial hk hsg)) 0-
      receiverTwoCellOuter k (receiverContactActualVertex p) (fun _ => receiverContactDatum hk alpha p)=0
  rw [R.receiverSourceTrial_exterior hk hsg,receiverContactDatum_outer hk]
  simp [receiverSourceCornerValue]

theorem receiverContactSourceError_joint (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverTwoCellJoint k (receiverContactActualVertex p) (R.receiverContactSourceError hk hsg)=0 := by
  rw [receiverContactSourceError,map_sub,
    receiverContactJoint_pullback hsg (receiverContactWidth_pos R.positive).ne']
  simp [receiverTwoCellJoint]

theorem receiverContactSourceError_derivative (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (i : Fin 2) :
    directional stripDirectionT (R.receiverContactSourceError hk hsg i).val=
      directional stripDirectionT (receiverContactPullback k alpha p
        (R.receiverRestriction k (R.sourceReceiverField hk hsg)) i).val := by
  have he : receiverCharacteristicDerivative k (R.receiverContactSourceError hk hsg)=
      receiverCharacteristicDerivative k (receiverContactPullback k alpha p
        (R.receiverRestriction k (R.sourceReceiverField hk hsg))) := by
    rw [receiverContactSourceError,map_sub]
    have hz : receiverCharacteristicDerivative k (fun _ => receiverContactDatum hk alpha p)=0 := by
      funext j
      apply Subtype.ext
      exact receiverContactDatum_horizontal_zero hk
    rw [hz,sub_zero]
  exact congrArg (fun D : Fin 2 → totalDegreeSpace 2 (k-1) => (D i).val) he

/-- Exact raw contact decomposition; the original common anchor is
subtracted only afterwards by receiverInnerAnchoredEdge. -/
theorem sourceReceiver_contact_raw_decomposition
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverInnerRawTrace k alpha p (R.receiverRestriction k (R.sourceReceiverField hk hsg)) 2=
      receiverTwoCellInner k (receiverContactActualVertex p) (R.receiverContactSourceError hk hsg)+
        receiverTwoCellInner k (receiverContactActualVertex p)
          (fun _ => receiverContactDatum hk alpha p) := by
  rw [receiverContactSourceError,map_sub,
    receiverContactInner_pullback (receiverContactWidth_pos R.positive).ne']
  abel

end PhysicalModel
end RitzPk.Completion.Planar
