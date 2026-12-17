import RitzMain.Realization.CompactAffineTuples
import RitzMain.Realization.CentroidFlagRank

/-!
Compact normalized cut-simplex shape. Sign separation fixes a finite face
label space and protects every crossing denominator. The union of the
uncut tuples and all full face-flag centroid tuples is compact and stays
full affine rank, so one actual inradius bound works for every tuple.
-/

noncomputable section
set_option autoImplicit false
open Set Metric Finset
open scoped BigOperators Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ}

private theorem cutLabelPoint_continuousOn
    (K : Set (Fin (d + 1) → E)) (σ : Fin (d + 1) → Bool) (δ B : ℝ) (hδ : 0 < δ)
    (l : CutVertexLabel (Fin (d + 1))) (hl : l ∈ cutFaceLabels σ Finset.univ false) :
    ContinuousOn (fun z : (Fin (d + 1) → E) × (Fin (d + 1) → ℝ) => cutLabelPoint z.1 z.2 l)
      (K ×ˢ cutSignBox σ δ B) := by
  let A := K ×ˢ cutSignBox σ δ B
  cases l with
  | inl i =>
    exact ((continuous_apply i).comp continuous_fst).continuousOn
  | inr ij =>
    rcases ij with ⟨i, j⟩
    obtain ⟨_, hi, hj⟩ := (mem_cutFaceLabels_inr _ _ _ _ _).mp hl
    have hden (z : (Fin (d + 1) → E) × (Fin (d + 1) → ℝ)) (hz : z ∈ A) :
        z.2 j - z.2 i ≠ 0 := by
      have hni := (cutSignBox_strict_signs hδ hz.2 i).1.mpr hi
      have hpj := (cutSignBox_strict_signs hδ hz.2 j).2.mpr hj
      linarith
    have hLeft : ContinuousOn (fun z : (Fin (d + 1) → E) × (Fin (d + 1) → ℝ) =>
        z.2 j / (z.2 j - z.2 i)) A :=
      ((continuous_apply j).comp continuous_snd).continuousOn.div (by fun_prop) hden
    have hRight : ContinuousOn (fun z : (Fin (d + 1) → E) × (Fin (d + 1) → ℝ) =>
        (-z.2 i) / (z.2 j - z.2 i)) A :=
      (show ContinuousOn (fun z : (Fin (d + 1) → E) × (Fin (d + 1) → ℝ) => -z.2 i) A by fun_prop).div
        (by fun_prop) hden
    exact (hLeft.smul ((continuous_apply i).comp continuous_fst).continuousOn).add
      (hRight.smul ((continuous_apply j).comp continuous_fst).continuousOn)

theorem cutFaceFlagPoints_continuousOn
    (K : Set (Fin (d + 1) → E)) (σ : Fin (d + 1) → Bool) (δ B : ℝ) (hδ : 0 < δ)
    (F : CutFaceFlag σ) :
    ContinuousOn (fun z : (Fin (d + 1) → E) × (Fin (d + 1) → ℝ) => cutFaceFlagPoints σ F z.1 z.2)
      (K ×ˢ cutSignBox σ δ B) := by
  apply continuousOn_pi.mpr
  intro j
  let S := cutFaceLabels σ (F.val j).1 (F.val j).2
  have hFun : (fun z : (Fin (d + 1) → E) × (Fin (d + 1) → ℝ) => cutFaceFlagPoints σ F z.1 z.2 j) =
      (fun z => ∑ l ∈ S, S.centroidWeights ℝ l • cutLabelPoint z.1 z.2 l) := by
    funext z
    exact cutCentroid_eq_weighted_sum S (F.property.1 j) _
  rw [hFun]
  apply continuousOn_finsetSum
  intro l hl
  exact continuousOn_const.smul (cutLabelPoint_continuousOn K σ δ B hδ l
    (cutFaceLabels_subset_full σ (F.val j).1 (F.val j).2 hl))

/-- Exact physical geometry of a full normalized tuple. -/
def CutTupleGeometry (r B : ℝ) (p : Fin (d + 1) → E) : Prop :=
  closedBall (Finset.univ.centroid ℝ p) r ⊆ convexHull ℝ (range p) ∧
    2 * r ≤ diam (convexHull ℝ (range p)) ∧ diam (convexHull ℝ (range p)) ≤ B ∧
    r ≤ physicalInradius (convexHull ℝ (range p)) ∧
    diam (convexHull ℝ (range p)) / physicalInradius (convexHull ℝ (range p)) ≤ B / r

/-- A single positive radius works on the original normalized tuples and
all centroid simplices of every sign-separated labelled flag. Its choice
precedes the individual host, height vector, sign pattern and face flag. -/
theorem exists_uniform_cutFlag_and_uncut_geometry
    [FiniteDimensional ℝ E] [Nontrivial E] (hd : Module.finrank ℝ E = d)
    (K : Set (Fin (d + 1) → E)) (hK : IsCompact K)
    (hKInd : ∀ p ∈ K, AffineIndependent ℝ p) (Bdiam : ℝ) (hBdiam : 0 < Bdiam)
    (hKdiam : ∀ p ∈ K, diam (convexHull ℝ (range p)) ≤ Bdiam)
    (δ Bheight : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ (∀ p ∈ K, CutTupleGeometry r Bdiam p) ∧
      ∀ p ∈ K, ∀ σ : Fin (d + 1) → Bool, ∀ q ∈ cutSignBox σ δ Bheight,
        ∀ F : CutFaceFlag σ, CutTupleGeometry r Bdiam (cutFaceFlagPoints σ F p q) := by
  let T (σ : Fin (d + 1) → Bool) (F : CutFaceFlag σ) : Set (Fin (d + 1) → E) :=
    (fun z : (Fin (d + 1) → E) × (Fin (d + 1) → ℝ) => cutFaceFlagPoints σ F z.1 z.2) ''
      (K ×ˢ cutSignBox σ δ Bheight)
  let U := K ∪ ⋃ σ : Fin (d + 1) → Bool, ⋃ F : CutFaceFlag σ, T σ F
  have hComp : IsCompact U := by
    apply hK.union
    apply isCompact_iUnion
    intro σ
    apply isCompact_iUnion
    intro F
    exact (hK.prod (isCompact_cutSignBox σ δ Bheight)).image_of_continuousOn
      (cutFaceFlagPoints_continuousOn K σ δ Bheight hδ F)
  have hImage (v : Fin (d + 1) → E) (hv : v ∈ U) :
      AffineIndependent ℝ v ∧ diam (convexHull ℝ (range v)) ≤ Bdiam := by
    rcases hv with hp | hflag
    · exact ⟨hKInd v hp, hKdiam v hp⟩
    · obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hflag
      obtain ⟨F, hF⟩ := Set.mem_iUnion.mp hσ
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hF
      have hind := hKInd p hpq.1
      let b : AffineBasis (Fin (d + 1)) ℝ E :=
        ⟨p, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hd])⟩
      have hneg (i : Fin (d + 1)) := (cutSignBox_strict_signs hδ hpq.2 i).1
      have hpos (i : Fin (d + 1)) := (cutSignBox_strict_signs hδ hpq.2 i).2
      have hsub : convexHull ℝ (range (cutFaceFlagPoints σ F p q)) ⊆ convexHull ℝ (range p) := by
        apply convexHull_min _ (convex_convexHull ℝ _)
        rintro _ ⟨j, rfl⟩
        exact cutFaceFlagPoints_mem_original_hull b σ q hneg hpos F j
      exact ⟨cutFaceFlagPoints_affineIndependent b σ q hneg hpos F,
        (Metric.diam_mono hsub ((finite_range p).isCompact_convexHull ℝ).isBounded).trans (hKdiam p hpq.1)⟩
  obtain ⟨r, hr, hGeo⟩ := compact_full_affine_tuple_uniform_geometry hd U hComp
    (fun v hv => (hImage v hv).1) Bdiam hBdiam (fun v hv => (hImage v hv).2)
  refine ⟨r, hr, fun p hp => hGeo p (Or.inl hp), ?_⟩
  intro p hp σ q hq F
  exact hGeo _ (Or.inr (Set.mem_iUnion.mpr ⟨σ, Set.mem_iUnion.mpr ⟨F, ⟨(p, q), ⟨hp, hq⟩, rfl⟩⟩⟩))

/-- On all-negative cells there are no crossing labels, so the same flag
centroid tuple can be evaluated at arbitrary negative magnitudes. -/
theorem all_negative_cutFaceFlagPoints_independent_of_heights
    (F : CutFaceFlag (fun _ : Fin (d + 1) => true)) (p : Fin (d + 1) → E)
    (q q' : Fin (d + 1) → ℝ) :
    cutFaceFlagPoints (fun _ => true) F p q = cutFaceFlagPoints (fun _ => true) F p q' := by
  funext j
  let S := cutFaceLabels (fun _ => true) (F.val j).1 (F.val j).2
  change S.centroid ℝ (cutLabelPoint p q) = S.centroid ℝ (cutLabelPoint p q')
  rw [cutCentroid_eq_weighted_sum S (F.property.1 j), cutCentroid_eq_weighted_sum S (F.property.1 j)]
  apply Finset.sum_congr rfl
  rintro (i | ⟨i, k⟩) hi
  · rfl
  · have hbad := ((mem_cutFaceLabels_inr _ _ _ _ _).mp hi).2.2
    cases hbad

end RitzMain.Geometry.SmoothCut
