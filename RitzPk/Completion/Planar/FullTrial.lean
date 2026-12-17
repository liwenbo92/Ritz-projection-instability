import RitzPk.Completion.Planar.RetainedMatching
import RitzPk.Completion.Planar.FiniteTrialBudget

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzMain.Geometry.OrderedRefinement
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem receiverBoundaryFace_subset_retained_owner
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) :
    (receiverBoundaryFace alpha p e : Set (E 2)) ⊆
      (receiverInterpolationIndex hsg
        (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex (receiverBoundaryOwner e)))).val := by
  rw [receiverBoundaryFace_coe,receiverInterpolationIndex_vertices]
  apply Set.image_mono
  change receiverBoundaryLabels e ⊆ fullLabels
    (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex (receiverBoundaryOwner e)))
  fin_cases e <;> decide +kernel

/-- Every retained/receiver intersection is on at least one of the
four complete source boundary edges. Empty intersections are included. -/
theorem retained_receiver_pair_face : ∀ i : Fin 10, ∀ j : Fin 8,
    ∃ e : Fin 4,
      retainedFullLabels i ∩ fullLabels (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex j)) ⊆
        receiverBoundaryLabels e := by decide +kernel

theorem retained_receiver_matches (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 10) (j : Fin 8) (z : E 2)
    (hi : z ∈ frameTriangle alpha p (retainedFrameIndex i))
    (hj : z ∈ frameTriangle alpha p (receiverFrameIndex j)) :
    (retainedCollarPolynomial hk strip hp x i).val z=
      ((receiverInteriorField hk strip hp hsg x).val j).val z := by
  obtain ⟨e,hsub⟩ := retained_receiver_pair_face i j
  have hcommon : z ∈ convexHull ℝ
      (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
        ((retainedFullLabels i ∩
          fullLabels (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex j)) :
            Finset (Fin 14)) : Set (Fin 14))) := by
    unfold retainedFullLabels
    rw [← frameTriangles_hull_inter hsg (retainedFrameIndex i) (receiverFrameIndex j)]
    exact ⟨hi,hj⟩
  have hface : z ∈ convexHull ℝ (receiverBoundaryFace alpha p e : Set (E 2)) := by
    rw [receiverBoundaryFace_coe]
    exact convexHull_mono (Set.image_mono hsub) hcommon
  have howner : z ∈ frameTriangle alpha p (retainedFrameIndex (receiverBoundaryOwner e)) := by
    rw [← receiverInterpolationIndex_frame_hull hsg]
    exact convexHull_mono (receiverBoundaryFace_subset_retained_owner hsg e) hface
  calc
    _ = (retainedCollarPolynomial hk strip hp x (receiverBoundaryOwner e)).val z :=
      retainedCollarPolynomial_matches hk strip hp he hsg x i (receiverBoundaryOwner e) z hi howner
    _ = _ := (receiverInteriorField_boundary hk strip hp hsg x j e z hj hface).symm

theorem frameIndex_retained_or_receiver (i : Fin 18) :
    (∃ a : Fin 10, retainedFrameIndex a=i) ∨ (∃ a : Fin 8, receiverFrameIndex a=i) := by
  by_cases hi : i.val < 10
  · exact Or.inl ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  · refine Or.inr ⟨⟨i.val-10,by omega⟩,?_⟩
    apply Fin.ext
    dsimp [receiverFrameIndex]
    omega

def fullTrialPolynomial (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 18) : totalDegreeSpace 2 k :=
  if h : i.val < 10 then retainedCollarPolynomial hk strip hp x ⟨i.val,h⟩
  else (receiverInteriorField hk strip hp hsg x).val ⟨i.val-10,by omega⟩

@[simp] theorem fullTrialPolynomial_retained (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 10) :
    fullTrialPolynomial hk strip hp hsg x (retainedFrameIndex i)=
      retainedCollarPolynomial hk strip hp x i := by
  simp [fullTrialPolynomial,retainedFrameIndex,i.isLt]

@[simp] theorem fullTrialPolynomial_receiver (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 8) :
    fullTrialPolynomial hk strip hp hsg x (receiverFrameIndex i)=
      (receiverInteriorField hk strip hp hsg x).val i := by
  have h : ¬(receiverFrameIndex i).val < 10 := by dsimp [receiverFrameIndex]; omega
  unfold fullTrialPolynomial
  refine Eq.trans (dif_neg h) ?_
  exact congrArg (receiverInteriorField hk strip hp hsg x).val
    (Fin.ext (by dsimp [receiverFrameIndex]; omega))

/-- One concrete matched field on exactly the eighteen original cells. -/
def fullTrialField (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) :
    matchedLocalPk (fun _ : Fin 18 => k) (frameTriangle alpha p) :=
  ⟨fullTrialPolynomial hk strip hp hsg x,by
    intro i j z hi hj
    rcases frameIndex_retained_or_receiver i with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases frameIndex_retained_or_receiver j with ⟨b,rfl⟩|⟨b,rfl⟩
    · simp only [fullTrialPolynomial_retained]
      exact retainedCollarPolynomial_matches hk strip hp he hsg x a b z hi hj
    · simp only [fullTrialPolynomial_retained,fullTrialPolynomial_receiver]
      exact retained_receiver_matches hk strip hp he hsg x a b z hi hj
    · simp only [fullTrialPolynomial_retained,fullTrialPolynomial_receiver]
      exact (retained_receiver_matches hk strip hp he hsg x b a z hj hi).symm
    · simp only [fullTrialPolynomial_receiver]
      exact (receiverInteriorField hk strip hp hsg x).property a b z hi hj⟩

theorem fullTrialField_root (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 18) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : edgePoint p e t ∈ frameTriangle alpha p i) :
    ((fullTrialField hk strip hp he hsg x).val i).val (edgePoint p e t)=
      lineValue (physicalTrialEdgeTrace hk x e) t := by
  rw [(fullTrialField hk strip hp he hsg x).property i
    (retainedFrameIndex (trialRootOwner e)) _ hi (trialRootOwner_mem alpha p e t ht)]
  change (fullTrialPolynomial hk strip hp hsg x (retainedFrameIndex (trialRootOwner e))).val _=_
  rw [fullTrialPolynomial_retained]
  fin_cases e <;> exact literalPhysicalCollarTrial_root hk strip hp x _ t ht

theorem fullTrialField_central (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 18) (e : Fin 4)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : centralEdgePoint alpha p e t ∈ frameTriangle alpha p i) :
    ((fullTrialField hk strip hp he hsg x).val i).val (centralEdgePoint alpha p e t)=
      lineValue (physicalTrialEdgeTrace hk (physicalTrialCentralState hk p.eta p.epsilon x) e) t+
        p.epsilon*physicalTrialCommonVelocity alpha p.eta x.1.val := by
  rw [(fullTrialField hk strip hp he hsg x).property i
    (retainedFrameIndex (trialCentralOwner e)) _ hi (trialCentralOwner_mem alpha p e t ht)]
  change (fullTrialPolynomial hk strip hp hsg x (retainedFrameIndex (trialCentralOwner e))).val _=_
  rw [fullTrialPolynomial_retained]
  have hvalue : (retainedCollarPolynomial hk strip hp x (trialCentralOwner e)).val
      (centralEdgePoint alpha p e t)=
    lineValue (physicalTrialEdgeTrace hk x e+p.epsilon • physicalTrialRawEdgeVelocity hk p.eta x e) t := by
    fin_cases e <;> exact literalPhysicalCollarTrial_child hk strip hp x _ t ht
  rw [hvalue,← physicalTrialCentralState_raw_edge]
  rfl

theorem retainedFullLabels_disjoint_receiver_cap : ∀ i : Fin 10, ∀ j : Fin 2,
    retainedFullLabels i ∩ fullLabels (capIndex 1 j)=∅ := by decide +kernel

theorem fullTrialField_constant_on_receiver_cap (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 18) (j : Fin 2) (z : E 2)
    (hi : z ∈ frameTriangle alpha p i)
    (hj : z ∈ simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
      (receiverInterpolationIndex hsg (capIndex 1 j))) :
    ((fullTrialField hk strip hp he hsg x).val i).val z=receiverTrialCommonValue x := by
  rcases frameIndex_retained_or_receiver i with ⟨a,rfl⟩|⟨a,rfl⟩
  · have hi' : z ∈ simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)
        (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex a))) := by
      rwa [receiverInterpolationIndex_frame_hull]
    have hcommon := (receiverInterpolationComplex alpha p hsg).convexHull_inter_convexHull
      (receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex a))).property.1
      (receiverInterpolationIndex hsg (capIndex 1 j)).property.1
    have hz : z ∈ convexHull ℝ
        (((receiverInterpolationIndex hsg (RitzPk.PlanarGeometry.frameIndex (retainedFrameIndex a))).val : Set (E 2)) ∩
          ((receiverInterpolationIndex hsg (capIndex 1 j)).val : Set (E 2))) :=
      hcommon ▸ (show z ∈ convexHull ℝ _ ∩ convexHull ℝ _ from ⟨hi',hj⟩)
    rw [receiverInterpolationIndex_vertices,receiverInterpolationIndex_vertices,
      ← Set.image_inter (euclideanFullVertex_injective alpha p.u p.eta p.zeta p.epsilon hsg),
      ← Finset.coe_inter] at hz
    change z ∈ convexHull ℝ
      (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon ''
        ((retainedFullLabels a ∩ fullLabels (capIndex 1 j) : Finset (Fin 14)) : Set (Fin 14))) at hz
    rw [retainedFullLabels_disjoint_receiver_cap] at hz
    simp at hz
  · change (fullTrialPolynomial hk strip hp hsg x (receiverFrameIndex a)).val z=_
    rw [fullTrialPolynomial_receiver]
    exact receiverInteriorField_constant_on_cap hk strip hp hsg x a j z hi hj

end RitzPk.Completion.Planar
