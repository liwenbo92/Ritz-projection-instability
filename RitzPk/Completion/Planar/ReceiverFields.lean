import RitzPk.Completion.Planar.RetainedMatching
import RitzPk.Completion.Planar.ReceiverHomothety

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

abbrev ReceiverFields (k : ℕ) (alpha : ℝ) (p : Parameters) :=
  matchedLocalPk (fun _ : Fin 8 => k)
    (fun i => frameTriangle alpha p (receiverFrameIndex i))

instance receiverFields_finiteDimensional (k : ℕ) (alpha : ℝ) (p : Parameters) :
    FiniteDimensional ℝ (ReceiverFields k alpha p) :=
  matchedLocalPk_finiteDimensional _ _

abbrev ReceiverExterior (k : ℕ) := Fin 4 → totalDegreeSpace 1 k

def receiverCellLabels (i : Fin 8) : Finset (Fin 14) :=
  fullLabels (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))

theorem receiverCell_compact
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 8) :
    IsCompact (frameTriangle alpha p (receiverFrameIndex i)) := by
  rw [← receiverInterpolationIndex_frame_hull hsg]
  exact simplicialTopCellHull_isCompact _ _

theorem receiverCell_interior_nonempty
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 8) :
    (interior (frameTriangle alpha p (receiverFrameIndex i))).Nonempty := by
  rw [← receiverReferenceBasis_hull hsg]
  exact affineBasisHull_interior_nonempty _

theorem receiverCell_vertex
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (i : Fin 8) (v : Fin 14) (hv : v ∈ receiverCellLabels i) :
    euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v ∈
      frameTriangle alpha p (receiverFrameIndex i) := by
  rw [← receiverReferenceBasis_hull hsg]
  apply subset_convexHull
  rw [fullFilledBasis_range]
  exact ⟨v,hv,rfl⟩

def receiverIncidenceBridge : Fin 8 → Fin 8 := ![0,6,3,0,0,0,0,0]
def receiverIncidenceFirstVertex : Fin 8 → Fin 14 := ![2,6,8,2,2,2,10,10]
def receiverIncidenceLastVertex : Fin 8 → Fin 14 := ![2,10,2,2,2,2,2,2]

theorem receiverIncidence_labels (i : Fin 8) :
    receiverIncidenceFirstVertex i ∈ receiverCellLabels i ∧
    receiverIncidenceFirstVertex i ∈ receiverCellLabels (receiverIncidenceBridge i) ∧
    receiverIncidenceLastVertex i ∈ receiverCellLabels (receiverIncidenceBridge i) ∧
    receiverIncidenceLastVertex i ∈ receiverCellLabels 0 := by
  fin_cases i <;> decide +kernel

/-- Two literal shared-vertex steps connect each receiver triangle to
triangle 0. No polynomial coefficient is removed in this argument. -/
theorem receiverCells_connected
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i j : Fin 8) :
    Relation.ReflTransGen
      (fun a b => ∃ z, z ∈ frameTriangle alpha p (receiverFrameIndex a) ∧
        z ∈ frameTriangle alpha p (receiverFrameIndex b)) i j := by
  have hedge (a b : Fin 8) (v : Fin 14)
      (ha : v ∈ receiverCellLabels a) (hb : v ∈ receiverCellLabels b) :
      Relation.ReflTransGen
        (fun c d => ∃ z, z ∈ frameTriangle alpha p (receiverFrameIndex c) ∧
          z ∈ frameTriangle alpha p (receiverFrameIndex d)) a b :=
    Relation.ReflTransGen.single ⟨_,receiverCell_vertex hsg a v ha,
      receiverCell_vertex hsg b v hb⟩
  obtain ⟨hi₁,hi₂,hi₃,hi₄⟩ := receiverIncidence_labels i
  obtain ⟨hj₁,hj₂,hj₃,hj₄⟩ := receiverIncidence_labels j
  exact ((hedge i (receiverIncidenceBridge i) _ hi₁ hi₂).trans
    (hedge (receiverIncidenceBridge i) 0 _ hi₃ hi₄)).trans
    ((hedge 0 (receiverIncidenceBridge j) _ hj₄ hj₃).trans
      (hedge (receiverIncidenceBridge j) j _ hj₂ hj₁))

def receiverExteriorTrace (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverFields k alpha p →ₗ[ℝ] ReceiverExterior k where
  toFun U e := ⟨fun z => (U.val (receiverInteriorEdgeOwner e)).val
      (receiverSourceEdgeAffine alpha p e z),
    totalDegree_comp_affine (U.val (receiverInteriorEdgeOwner e)).property
      (receiverSourceEdgeAffine alpha p e)⟩
  map_add' U V := rfl
  map_smul' c U := rfl

@[simp] theorem receiverExteriorTrace_value (U : ReceiverFields k alpha p)
    (e : Fin 4) (t : ℝ) :
    lineValue (receiverExteriorTrace k alpha p U e) t=
      (U.val (receiverInteriorEdgeOwner e)).val (receiverSourceEdgePoint alpha p e t) := by
  change (U.val _).val (receiverSourceEdgeAffine alpha p e (linePoint t))=_
  rw [receiverSourceEdgeAffine_linePoint]

theorem receiverExterior_owner_contains
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (e : Fin 4) (z : E 2)
    (hz : z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))) :
    z ∈ frameTriangle alpha p (receiverFrameIndex (receiverInteriorEdgeOwner e)) := by
  rw [← receiverInterpolationIndex_frame_hull hsg]
  exact convexHull_mono (receiverBoundaryFace_subset_interior_owner hsg e) hz

theorem receiverExterior_constant_detected (U : ReceiverFields k alpha p)
    (hU : ∃ c : ℝ, ∀ i z, (U.val i).val z=c)
    (htrace : receiverExteriorTrace k alpha p U=0) : U=0 := by
  obtain ⟨c,hc⟩ := hU
  have hz := congrArg (fun q : ReceiverExterior k => lineValue (q 0) 0) htrace
  rw [receiverExteriorTrace_value,hc] at hz
  have hc0 : c=0 := hz
  ext i z
  exact (hc i z).trans hc0

theorem receiverBare_kernel_positive
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    kernelPositive
      (matchedEnergyAction (degree := fun _ : Fin 8 => k) (receiverCell_compact hsg))
      (receiverExteriorTrace k alpha p) :=
  matchedEnergy_rootKernel_positive (receiverCell_compact hsg)
    (receiverCell_interior_nonempty hsg) (receiverCells_connected hsg)
    (receiverExteriorTrace k alpha p) receiverExterior_constant_detected

/-- Owners of the whole child edges F,U,V,B. Their physical source
labels are respectively {11,12}, {11,10}, {13,10}, {12,13}. -/
def receiverInnerEdgeOwner : Fin 4 → Fin 8 := ![4,5,6,2]

def receiverInnerVertex (alpha : ℝ) (p : Parameters) (v : Fin 4) : E 2 :=
  ofPoint (placement alpha p.u p.eta p.epsilon (receiverChild p.u p.eta p.zeta v))

def receiverInnerEdgeAffine (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    E 1 →ᵃ[ℝ] E 2 :=
  (AffineMap.lineMap (receiverInnerVertex alpha p (edgeVertices e 0))
    (receiverInnerVertex alpha p (edgeVertices e 1))).comp
      (traceCoordinate (0 : Fin 1)).toAffineMap

@[simp] theorem receiverInnerEdgeAffine_linePoint (e : Fin 4) (t : ℝ) :
    receiverInnerEdgeAffine alpha p e (linePoint t)=
      trialReceiverChildPoint alpha p e t := by
  simp [receiverInnerEdgeAffine,receiverInnerVertex,traceCoordinate,linePoint,
    trialReceiverChildPoint,AffineMap.lineMap_apply_module]

def receiverInnerRawTrace (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverFields k alpha p →ₗ[ℝ] ReceiverExterior k where
  toFun U e := ⟨fun z => (U.val (receiverInnerEdgeOwner e)).val
      (receiverInnerEdgeAffine alpha p e z),
    totalDegree_comp_affine (U.val (receiverInnerEdgeOwner e)).property
      (receiverInnerEdgeAffine alpha p e)⟩
  map_add' U V := rfl
  map_smul' c U := rfl

@[simp] theorem receiverInnerRawTrace_value (U : ReceiverFields k alpha p)
    (e : Fin 4) (t : ℝ) :
    lineValue (receiverInnerRawTrace k alpha p U e) t=
      (U.val (receiverInnerEdgeOwner e)).val (trialReceiverChildPoint alpha p e t) := by
  change (U.val _).val (receiverInnerEdgeAffine alpha p e (linePoint t))=_
  rw [receiverInnerEdgeAffine_linePoint]

theorem receiverInner_owner_vertex
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) (a : Fin 2) :
    receiverInnerVertex alpha p (edgeVertices e a) ∈
      frameTriangle alpha p (receiverFrameIndex (receiverInnerEdgeOwner e)) := by
  have he : receiverInnerVertex alpha p (edgeVertices e a)=
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon
        ⟨10+(edgeVertices e a).val,by omega⟩ := by
    fin_cases e <;> fin_cases a <;> rfl
  rw [he]
  apply receiverCell_vertex hsg
  fin_cases e <;> fin_cases a <;> decide +kernel

theorem receiverInner_owner_contains
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    trialReceiverChildPoint alpha p e t ∈
      frameTriangle alpha p (receiverFrameIndex (receiverInnerEdgeOwner e)) :=
  (convex_convexHull ℝ _) (receiverInner_owner_vertex hsg e 0)
    (receiverInner_owner_vertex hsg e 1) (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem receiverInnerRawTrace_corner
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) (e f : Fin 4) (a b : Fin 2)
    (hab : edgeVertices e a=edgeVertices f b) :
    lineValue (receiverInnerRawTrace k alpha p U e) (a.val : ℝ)=
      lineValue (receiverInnerRawTrace k alpha p U f) (b.val : ℝ) := by
  have hendpoint (g : Fin 4) (c : Fin 2) :
      trialReceiverChildPoint alpha p g (c.val : ℝ)=
        receiverInnerVertex alpha p (edgeVertices g c) := by
    fin_cases c <;> simp [trialReceiverChildPoint,receiverInnerVertex]
  rw [receiverInnerRawTrace_value,receiverInnerRawTrace_value,hendpoint,hendpoint,hab]
  exact U.property _ _ _ (hab ▸ receiverInner_owner_vertex hsg e a)
    (receiverInner_owner_vertex hsg f b)

def receiverInnerAnchor (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverFields k alpha p →ₗ[ℝ] ℝ where
  toFun U := lineValue (receiverInnerRawTrace k alpha p U 0) alpha
  map_add' U V := rfl
  map_smul' c U := rfl

def receiverInnerAnchoredEdge (k : ℕ) (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    ReceiverFields k alpha p →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun U := receiverInnerRawTrace k alpha p U e-
    lineConstant k (receiverInnerAnchor k alpha p U)
  map_add' U V := by
    simp only [map_add,Pi.add_apply,lineConstant_add]
    abel
  map_smul' c U := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,lineConstant_mul,smul_sub,RingHom.id_apply]

/-- One common inner anchor, followed by the existing complete trace
space. The endpoint conditions follow from whole-field matching. -/
def receiverInnerFullTrace
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ReceiverFields k alpha p →ₗ[ℝ] PlanarFullTrace k alpha where
  toFun U := {
    F := receiverInnerAnchoredEdge k alpha p 0 U
    U := receiverInnerAnchoredEdge k alpha p 1 U
    V := receiverInnerAnchoredEdge k alpha p 2 U
    B := receiverInnerAnchoredEdge k alpha p 3 U
    anchor := by simp [receiverInnerAnchoredEdge,receiverInnerAnchor]
    r_match := by
      simpa [receiverInnerAnchoredEdge,lineValue_sub,lineValue_constant] using
        receiverInnerRawTrace_corner hsg U 1 0 0 0 (by rfl)
    a_match := by
      simpa [receiverInnerAnchoredEdge,lineValue_sub,lineValue_constant] using
        receiverInnerRawTrace_corner hsg U 1 2 1 1 (by rfl)
    v_match := by
      simpa [receiverInnerAnchoredEdge,lineValue_sub,lineValue_constant] using
        receiverInnerRawTrace_corner hsg U 3 0 0 1 (by rfl)
    p_match := by
      simpa [receiverInnerAnchoredEdge,lineValue_sub,lineValue_constant] using
        receiverInnerRawTrace_corner hsg U 3 2 1 0 (by rfl) }
  map_add' U V := by
    apply fullTrace_ext <;> exact map_add _ U V
  map_smul' c U := by
    apply fullTrace_ext <;> exact map_smul _ c U

def receiverInnerState (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ReceiverFields k alpha p →ₗ[ℝ] PlanarState k alpha :=
  (planarTraceLinearEquiv hk).toLinearMap.comp (receiverInnerFullTrace hsg)

theorem receiverInnerFullTrace_edge
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) (e : Fin 4) :
    edgePolynomial (receiverInnerFullTrace hsg U) e=
      receiverInnerAnchoredEdge k alpha p e U := by
  fin_cases e <;> rfl

theorem receiverInnerState_constant (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (c : ℝ) :
    receiverInnerState hk hsg
      (constantMatched (fun _ : Fin 8 => k)
        (fun i => frameTriangle alpha p (receiverFrameIndex i)) c)=0 := by
  have htrace : receiverInnerFullTrace hsg
      (constantMatched (fun _ : Fin 8 => k)
        (fun i => frameTriangle alpha p (receiverFrameIndex i)) c)=0 := by
    apply fullTrace_ext <;> apply Subtype.ext <;> funext z <;>
      change c-c=0 <;> ring
  simp only [receiverInnerState,LinearMap.comp_apply,htrace,map_zero]

end RitzPk.Completion.Planar
