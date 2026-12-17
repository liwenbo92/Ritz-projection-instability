import RitzPk.Completion.Planar.ReceiverBoundary
import RitzPk.Seeds.PlanarFullComplex
import RitzPk.Geometry.IndexedBasisGeometry
import RitzPk.Interface.FullNodalExtension

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzMain.Geometry.OrderedRefinement
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- Literal labels of A-N, N-C, C-B, B-A in the full source mesh. -/
def receiverBoundaryLabels : Fin 4 → Finset (Fin 14) :=
  ![{6,9},{9,2},{2,8},{8,6}]

def receiverBoundaryFace (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    Finset (E 2) :=
  (receiverBoundaryLabels e).image
    (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon)

theorem receiverBoundaryFace_coe (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    (receiverBoundaryFace alpha p e : Set (E 2))=
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
        (receiverBoundaryLabels e : Set (Fin 14)) := by
  ext y
  simp [receiverBoundaryFace]

theorem receiverBoundaryFace_endpoints (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    (receiverBoundaryFace alpha p e : Set (E 2))=
      {receiverSourceVertex alpha p e,receiverSourceVertex alpha p (e+1)} := by
  rw [receiverBoundaryFace_coe]
  have h (a b : Fin 14) :
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon '' (↑({a,b} : Finset _) : Set _) =
      {euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon a,
       euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon b} := by
    simp [Set.image_insert_eq,Set.image_singleton]
  fin_cases e
  · exact h 6 9
  · exact h 9 2
  · exact h 2 8
  · exact h 8 6

theorem receiverSourceEdgePoint_mem_boundaryFace (alpha : ℝ) (p : Parameters)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    receiverSourceEdgePoint alpha p e t ∈
      convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2)) := by
  rw [receiverBoundaryFace_endpoints]
  apply (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (sub_nonneg.mpr ht.2) ht.1
  ring

abbrev receiverInterpolationComplex (alpha : ℝ) (p : Parameters)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :=
  (filledMesh alpha p.u p.eta p.zeta p.epsilon hsg).complex

def receiverInterpolationVertices (alpha : ℝ) (p : Parameters) : Finset (E 2) :=
  Finset.univ.image (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon)

def receiverInterpolationIndex (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (i : Fin 22) : simplicialTopCells (receiverInterpolationComplex alpha p hsg) :=
  basisTopIndex (fullFilledBasis alpha p.u p.eta p.zeta p.epsilon hsg)
    (fullFilledBasis_inter alpha p.u p.eta p.zeta p.epsilon hsg) i

theorem receiverInterpolationIndex_vertices
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 22) :
    ((receiverInterpolationIndex hsg i).val : Set (E 2))=
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
        (fullLabels i : Set (Fin 14)) := by
  change (basisCellVertices (fullFilledBasis alpha p.u p.eta p.zeta p.epsilon hsg i) :
    Set (E 2))=_
  rw [coe_basisCellVertices,fullFilledBasis_range]

theorem receiverInterpolationVertices_cover
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (s : simplicialTopCells (receiverInterpolationComplex alpha p hsg)) :
    (s.val : Set (E 2)) ⊆ receiverInterpolationVertices alpha p := by
  obtain ⟨i,rfl⟩ := basisTopIndex_surj
    (fullFilledBasis alpha p.u p.eta p.zeta p.epsilon hsg)
    (fullFilledBasis_inter alpha p.u p.eta p.zeta p.epsilon hsg) s
  change ((receiverInterpolationIndex hsg i).val : Set (E 2)) ⊆ _
  rw [receiverInterpolationIndex_vertices]
  rintro y ⟨a,ha,rfl⟩
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩

/-- The receiver exterior edges are actual faces, witnessed by their
retained owners in the same filled source complex. -/
theorem receiverBoundaryFace_mem
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) :
    receiverBoundaryFace alpha p e ∈ (receiverInterpolationComplex alpha p hsg).faces := by
  apply (simplicialComplexFromBases_mem_faces _
    (fullFilledBasis_inter alpha p.u p.eta p.zeta p.epsilon hsg) _).mpr
  refine ⟨?_,RitzPk.PlanarGeometry.frameIndex
    (retainedFrameIndex (receiverBoundaryOwner e)),?_⟩
  · fin_cases e <;> simp [receiverBoundaryFace,receiverBoundaryLabels]
  · rw [receiverBoundaryFace_coe,fullFilledBasis_range]
    apply Set.image_mono
    change receiverBoundaryLabels e ⊆ fullLabels
      (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex (receiverBoundaryOwner e)))
    fin_cases e <;> decide +kernel

theorem receiverBoundaryFace_hull_inter
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e f : Fin 4) :
    convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2)) ∩
      convexHull ℝ (receiverBoundaryFace alpha p f : Set (E 2))=
    convexHull ℝ (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
      ((receiverBoundaryLabels e ∩ receiverBoundaryLabels f : Finset (Fin 14)) :
        Set (Fin 14))) := by
  rw [(receiverInterpolationComplex alpha p hsg).convexHull_inter_convexHull
    (receiverBoundaryFace_mem hsg e) (receiverBoundaryFace_mem hsg f),
    receiverBoundaryFace_coe,receiverBoundaryFace_coe,
    ← Set.image_inter (euclideanFullVertex_injective alpha p.u p.eta p.zeta p.epsilon hsg),
    Finset.coe_inter]

/-- The whole boundary datum agrees on every overlap, including the
nonadjacent-edge empty intersections. The latter uses embedded geometry,
not merely equality of endpoint values. -/
theorem receiverBoundaryAmbient_overlap (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (e f : Fin 4) :
    EqOn (receiverBoundaryAmbient hk strip hp x e).val
      (receiverBoundaryAmbient hk strip hp x f).val
      (convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2)) ∩
        convexHull ℝ (receiverBoundaryFace alpha p f : Set (E 2))) := by
  obtain ⟨hF,hB⟩ := receiverBoundaryAmbient_pairs hk strip hp x
  obtain ⟨hC,hA⟩ := receiverBoundaryAmbient_junctions hk strip hp x
  have hempty (a b : Fin 4)
      (hab : receiverBoundaryLabels a ∩ receiverBoundaryLabels b=∅) :
      EqOn (receiverBoundaryAmbient hk strip hp x a).val
        (receiverBoundaryAmbient hk strip hp x b).val
        (convexHull ℝ (receiverBoundaryFace alpha p a : Set (E 2)) ∩
          convexHull ℝ (receiverBoundaryFace alpha p b : Set (E 2))) := by
    rw [receiverBoundaryFace_hull_inter hsg,hab]
    simp
  have hsingle (a b : Fin 4) (v : Fin 14)
      (hab : receiverBoundaryLabels a ∩ receiverBoundaryLabels b={v})
      (hv : (receiverBoundaryAmbient hk strip hp x a).val
          (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v)=
        (receiverBoundaryAmbient hk strip hp x b).val
          (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v)) :
      EqOn (receiverBoundaryAmbient hk strip hp x a).val
        (receiverBoundaryAmbient hk strip hp x b).val
        (convexHull ℝ (receiverBoundaryFace alpha p a : Set (E 2)) ∩
          convexHull ℝ (receiverBoundaryFace alpha p b : Set (E 2))) := by
    rw [receiverBoundaryFace_hull_inter hsg,hab]
    simpa using hv
  fin_cases e <;> fin_cases f
  · intro z hz; rfl
  · intro z hz; exact congrArg (fun q : totalDegreeSpace 2 k => q.val z) hF
  · exact hempty 0 2 (by decide)
  · exact hsingle 0 3 6 (by decide) hA.symm
  · intro z hz; exact congrArg (fun q : totalDegreeSpace 2 k => q.val z) hF.symm
  · intro z hz; rfl
  · exact hsingle 1 2 2 (by decide) hC
  · exact hempty 1 3 (by decide)
  · exact hempty 2 0 (by decide)
  · exact hsingle 2 1 2 (by decide) hC.symm
  · intro z hz; rfl
  · intro z hz; exact congrArg (fun q : totalDegreeSpace 2 k => q.val z) hB
  · exact hsingle 3 0 6 (by decide) hA
  · exact hempty 3 1 (by decide)
  · intro z hz; exact congrArg (fun q : totalDegreeSpace 2 k => q.val z) hB.symm
  · intro z hz; rfl

theorem receiverBoundaryFace_disjoint_cap
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) (j : Fin 2) :
    Disjoint (convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2)))
      (simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
        (receiverInterpolationIndex hsg (capIndex 1 j))) := by
  have hlabels : receiverBoundaryLabels e ∩ fullLabels (capIndex 1 j)=∅ := by
    fin_cases e <;> fin_cases j <;> decide
  apply Set.disjoint_iff_inter_eq_empty.mpr
  change convexHull ℝ _ ∩ convexHull ℝ
    (((receiverInterpolationIndex hsg (capIndex 1 j)).val) : Set (E 2))=∅
  rw [(receiverInterpolationComplex alpha p hsg).convexHull_inter_convexHull
    (receiverBoundaryFace_mem hsg e)
    (receiverInterpolationIndex hsg (capIndex 1 j)).property.1,
    receiverBoundaryFace_coe,receiverInterpolationIndex_vertices,
    ← Set.image_inter (euclideanFullVertex_injective alpha p.u p.eta p.zeta p.epsilon hsg),
    ← Finset.coe_inter,hlabels]
  simp

/-- One actual global nodal scalar datum. Edge selection depends only
on the geometry; compatibility proves its value is independent of the
selected incident edge. Off the outer receiver boundary it is constant. -/
def receiverNodalData (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (z : E 2) : ℝ :=
  if h : ∃ e : Fin 4, z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))
  then (receiverBoundaryAmbient hk strip hp x h.choose).val z
  else receiverTrialCommonValue x

theorem receiverNodalData_boundary (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (e : Fin 4) :
    EqOn (receiverNodalData hk strip hp x)
      (receiverBoundaryAmbient hk strip hp x e).val
      (convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))) := by
  intro z hz
  unfold receiverNodalData
  split_ifs with h
  · exact receiverBoundaryAmbient_overlap hk strip hp hsg x h.choose e
      ⟨h.choose_spec,hz⟩
  · exact (h ⟨e,hz⟩).elim

theorem receiverNodalData_cap (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (j : Fin 2) :
    EqOn (receiverNodalData hk strip hp x) (fun _ => receiverTrialCommonValue x)
      (simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
        (receiverInterpolationIndex hsg (capIndex 1 j))) := by
  intro z hz
  unfold receiverNodalData
  split_ifs with h
  · exact (Set.disjoint_left.mp (receiverBoundaryFace_disjoint_cap hsg h.choose j)
      h.choose_spec hz).elim
  · rfl

def receiverNodalInterpolant (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    matchedLocalPk
      (fun _ : simplicialTopCells (receiverInterpolationComplex alpha p hsg) => k)
      (simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)) :=
  globalPkInterpolant (k := k) (receiverInterpolationComplex alpha p hsg)
    (receiverInterpolationVertices alpha p) (receiverNodalData hk strip hp x)

/-- Exactly the original receiver cells 10,...,17 in source order. -/
def receiverFrameIndex (i : Fin 8) : Fin 18 := ⟨10+i.val,by omega⟩

theorem receiverInterpolationIndex_frame_hull
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 18) :
    simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
      (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex i))=
        frameTriangle alpha p i := by
  refine Eq.trans (basisTopIndex_hull
    (fullFilledBasis alpha p.u p.eta p.zeta p.epsilon hsg)
    (fullFilledBasis_inter alpha p.u p.eta p.zeta p.epsilon hsg)
    (RitzPk.PlanarGeometry.frameIndex i)) ?_
  change convexHull ℝ (range (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg i))=_
  unfold frameTriangle
  apply congrArg (convexHull ℝ)
  apply congrArg Set.range
  funext a
  fin_cases i <;> rfl

/-- Concrete receiver polynomials, obtained from one globally matched
interpolant and then restricted to the original eight source cells. -/
def receiverInteriorField (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    matchedLocalPk (fun _ : Fin 8 => k)
      (fun i => frameTriangle alpha p (receiverFrameIndex i)) :=
  ⟨fun i => (receiverNodalInterpolant hk strip hp hsg x).val
      (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))),by
    intro i j z hi hj
    apply (receiverNodalInterpolant hk strip hp hsg x).property
    · rwa [receiverInterpolationIndex_frame_hull]
    · rwa [receiverInterpolationIndex_frame_hull]⟩

/-- The receiver-side owner indices of its four exterior edges. -/
def receiverInteriorEdgeOwner : Fin 4 → Fin 8 := ![7,0,3,1]

theorem receiverBoundaryFace_subset_interior_owner
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) :
    (receiverBoundaryFace alpha p e : Set (E 2)) ⊆
      (receiverInterpolationIndex hsg
        (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex (receiverInteriorEdgeOwner e)))).val := by
  rw [receiverBoundaryFace_coe,receiverInterpolationIndex_vertices]
  apply Set.image_mono
  change receiverBoundaryLabels e ⊆ fullLabels
    (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex (receiverInteriorEdgeOwner e)))
  fin_cases e <;> decide +kernel

/-- Every receiver cell incident to an exterior edge has the exact
complete retained-collar polynomial there. The equality is on the whole
closed interface, not just the degree-k interpolation nodes. -/
theorem receiverInteriorField_boundary (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 8) (e : Fin 4) (z : E 2)
    (hi : z ∈ frameTriangle alpha p (receiverFrameIndex i))
    (he : z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2))) :
    ((receiverInteriorField hk strip hp hsg x).val i).val z=
      (receiverBoundaryAmbient hk strip hp x e).val z := by
  let owner := receiverInterpolationIndex hsg
    (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex (receiverInteriorEdgeOwner e)))
  have hsub : (receiverBoundaryFace alpha p e : Set (E 2)) ⊆ owner.val :=
    receiverBoundaryFace_subset_interior_owner hsg e
  have howner : z ∈ simplicialTopCellHull (receiverInterpolationComplex alpha p hsg) owner :=
    convexHull_mono hsub he
  have hreproduce := globalCellInterpolant_face (k := k)
    (receiverInterpolationComplex alpha p hsg) (receiverInterpolationVertices alpha p)
    (receiverInterpolationVertices_cover hsg) hk owner
    (receiverBoundaryFace alpha p e : Set (E 2)) hsub
    (receiverNodalData hk strip hp x) (receiverBoundaryAmbient hk strip hp x e)
    (receiverNodalData_boundary hk strip hp hsg x e) he
  exact ((receiverNodalInterpolant hk strip hp hsg x).property _ owner z
    (by rwa [receiverInterpolationIndex_frame_hull]) howner).trans hreproduce

/-- The receiver extension has the chosen constant on every point
incident to its filled child cap. Therefore every full child-boundary
polynomial is constant; no high-order child mode survives in the quotient. -/
theorem receiverInteriorField_constant_on_cap (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 8) (j : Fin 2) (z : E 2)
    (hi : z ∈ frameTriangle alpha p (receiverFrameIndex i))
    (hj : z ∈ simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
      (receiverInterpolationIndex hsg (capIndex 1 j))) :
    ((receiverInteriorField hk strip hp hsg x).val i).val z=receiverTrialCommonValue x := by
  let cap := receiverInterpolationIndex hsg (capIndex 1 j)
  let c : totalDegreeSpace 2 k := ⟨fun _ => receiverTrialCommonValue x,const_mem 2 k _⟩
  have hdata : EqOn (receiverNodalData hk strip hp x) c.val
      (convexHull ℝ (cap.val : Set (E 2))) := receiverNodalData_cap hk strip hp hsg x j
  have hreproduce := globalCellInterpolant_face (k := k)
    (receiverInterpolationComplex alpha p hsg) (receiverInterpolationVertices alpha p)
    (receiverInterpolationVertices_cover hsg) hk cap (cap.val : Set (E 2))
    (fun _ h => h) (receiverNodalData hk strip hp x) c hdata hj
  exact ((receiverNodalInterpolant hk strip hp hsg x).property _ cap z
    (by rwa [receiverInterpolationIndex_frame_hull]) hj).trans hreproduce

end RitzPk.Completion.Planar
