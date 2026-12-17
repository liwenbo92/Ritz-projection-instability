import RitzMain.Realization.CanonicalCutFaceCentroid

/-!
The compact normalized geometry accepts an actual strict chain of exposed
faces, with the canonical centroid of each face. Entirely negative cells
may have arbitrary negative heights, since the same flags can be evaluated
at a fixed normalized negative height. The canonical apex is a genuine
intrinsic interior point for later coning.
-/

noncomputable section
set_option autoImplicit false
open Set Finset
open scoped BigOperators Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Geometry.AffineInterpolation (nodal)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ}

private theorem cut_centroid_mem_intrinsicInterior [FiniteDimensional ℝ E]
    (V : Finset E) (hV : V.Nonempty) :
    V.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (V : Set E)) := by
  let P := convexHull ℝ (V : Set E)
  let c := V.centroid ℝ id
  have hc : c ∈ P := V.centroid_mem_convexHull (R := ℝ) hV
  have hclosed : IsClosed P := (V.finite_toSet.isCompact_convexHull ℝ).isClosed
  by_contra hnot
  have hcFront : c ∈ intrinsicFrontier ℝ P := by
    rw [← closure_sdiff_intrinsicInterior, hclosed.closure_eq]
    exact ⟨hc, hnot⟩
  obtain ⟨G, hG, hcG⟩ := exists_proper_supporting_face_of_mem_intrinsicFrontier
    (convex_convexHull ℝ _) hclosed hcFront
  obtain ⟨L, hLevel, hUpper⟩ := exposing_functional_level_at hG.2.2 hcG
  have hVG : ¬ (V : Set E) ⊆ G := by
    intro h
    exact hG.2.1 (Set.Subset.antisymm hG.2.2.subset
      (convexHull_min h (hG.2.2.convex (convex_convexHull ℝ _))))
  obtain ⟨v, hv, hvG⟩ := Set.not_subset.mp hVG
  have hstrict : L v < L c := by
    have hvP : v ∈ P := subset_convexHull ℝ _ hv
    apply (hUpper v hvP).lt_of_ne
    intro h
    exact hvG (hLevel.symm ▸ ⟨hvP, h⟩)
  have hp (i : E) : 0 < V.centroidWeights ℝ i := by
    rw [Finset.centroidWeights_apply]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hV))
  have hsum : L c < L c := by
    conv_lhs => rw [show c = V.centroid ℝ id from rfl, cutCentroid_eq_weighted_sum V hV id]
    simp only [map_sum, map_smul, smul_eq_mul, id_eq]
    calc
      _ < ∑ i ∈ V, V.centroidWeights ℝ i * L c := by
        apply Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left
          (hUpper i (subset_convexHull ℝ _ hi)) (hp i).le)
        exact ⟨v, hv, mul_lt_mul_of_pos_left hstrict (hp v)⟩
      _ = L c := by rw [← Finset.sum_mul, V.sum_centroidWeights_eq_one_of_nonempty ℝ hV, one_mul]
  exact (lt_irrefl _) hsum

theorem canonicalCutFaceCentroid_mem_intrinsicInterior
    (b : AffineBasis (Fin (d + 1)) ℝ E) (σ : Fin (d + 1) → Bool) (q : Fin (d + 1) → ℝ)
    (hn : ∀ i, q i < 0 ↔ σ i = true) (hp : ∀ i, 0 < q i ↔ σ i = false)
    {G : Set E} (hG : IsExposed ℝ (affineCutBody (basisCellVertices b) (nodal b q)) G)
    (hGne : G.Nonempty) : canonicalCutFaceCentroid G ∈ intrinsicInterior ℝ G := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional
  have hnz (i : Fin (d + 1)) : nodal b q (b i) ≠ 0 := by
    rw [RitzMain.Geometry.AffineInterpolation.nodal_vertex]
    cases hσ : σ i
    · exact ((hp i).mpr hσ).ne'
    · exact ((hn i).mpr hσ).ne
  obtain ⟨I, onCut, hLabel⟩ := exposed_affineCutFace_exists_label b (nodal b q) hnz hG hGne
  let S := cutFaceLabels σ I onCut
  let p := cutLabelPoint (b : Fin (d + 1) → E) q
  have hV := cutFace_label_image_eq_exposed_vertices b σ q hn hp I onCut
  rw [← hLabel] at hV
  have hFin : (cutFaceExposedVertices G).Finite := hV ▸ S.finite_toSet.image p
  have hHull : convexHull ℝ (hFin.toFinset : Set E) = G := by
    rw [hFin.coe_toFinset, ← hV, hLabel, labelledAffineCutFace_eq_hull b σ q hn hp]
  have hNe : hFin.toFinset.Nonempty := by
    by_contra hn
    have h := hGne
    rw [← hHull, Finset.not_nonempty_iff_eq_empty.mp hn, Finset.coe_empty, convexHull_empty] at h
    exact Set.not_nonempty_empty h
  rw [canonicalCutFaceCentroid, dif_pos hFin]
  exact Eq.mp (congrArg (fun S : Set E => hFin.toFinset.centroid ℝ id ∈ intrinsicInterior ℝ S) hHull)
    (cut_centroid_mem_intrinsicInterior hFin.toFinset hNe)

theorem mem_cutSignBox_of_abs_separation {ι : Type*} (q : ι → ℝ) (δ B : ℝ)
    (hq : ∀ i, δ ≤ |q i| ∧ |q i| ≤ B) :
    q ∈ cutSignBox (fun i => decide (q i < 0)) δ B := by
  intro i _
  have h := hq i
  by_cases hn : q i < 0
  · rw [abs_of_neg hn] at h
    simpa only [decide_eq_true hn, if_true, Set.mem_Icc] using
      (show -B ≤ q i ∧ q i ≤ -δ from ⟨by linarith [h.2], by linarith [h.1]⟩)
  · rw [abs_of_nonneg (le_of_not_gt hn)] at h
    simpa only [decide_eq_false hn, Bool.false_eq_true, if_false, Set.mem_Icc] using h

/-- The final normalized shape estimates on actual physical exposed face
flags, with a common choice of radius for mixed and uncut negative cells. -/
theorem exists_uniform_actual_cut_centroid_geometry
    [FiniteDimensional ℝ E] [Nontrivial E] (hd : Module.finrank ℝ E = d)
    (K : Set (Fin (d + 1) → E)) (hK : IsCompact K)
    (hKInd : ∀ p ∈ K, AffineIndependent ℝ p) (Bdiam : ℝ) (hBdiam : 0 < Bdiam)
    (hKdiam : ∀ p ∈ K, Metric.diam (convexHull ℝ (range p)) ≤ Bdiam)
    (δ Bheight : ℝ) (hδ : 0 < δ) (hδB : δ ≤ Bheight) :
    ∃ r : ℝ, 0 < r ∧ (∀ p ∈ K, CutTupleGeometry r Bdiam p) ∧
      ∀ b : AffineBasis (Fin (d + 1)) ℝ E, (b : Fin (d + 1) → E) ∈ K →
        ∀ q : Fin (d + 1) → ℝ,
          ((∀ i, δ ≤ |q i| ∧ |q i| ≤ Bheight) ∨ (∀ i, q i < 0)) →
          ∀ G : Fin (d + 1) → Set E, StrictMono G → (∀ j, (G j).Nonempty) →
            (∀ j, IsExposed ℝ (affineCutBody (basisCellVertices b) (nodal b q)) (G j)) →
            CutTupleGeometry r Bdiam (fun j => canonicalCutFaceCentroid (G j)) := by
  obtain ⟨r, hr, hUncut, hFlags⟩ := exists_uniform_cutFlag_and_uncut_geometry
    hd K hK hKInd Bdiam hBdiam hKdiam δ Bheight hδ
  refine ⟨r, hr, hUncut, ?_⟩
  intro b hb q hq G hStrict hNonempty hFaces
  have hParam : ∃ (σ : Fin (d + 1) → Bool) (q' : Fin (d + 1) → ℝ),
      q' ∈ cutSignBox σ δ Bheight ∧
      (∀ i, q i < 0 ↔ σ i = true) ∧ (∀ i, 0 < q i ↔ σ i = false) ∧
      (∀ F : CutFaceFlag σ, cutFaceFlagPoints σ F b q = cutFaceFlagPoints σ F b q') := by
    rcases hq with hBound | hNeg
    · let σ : Fin (d + 1) → Bool := fun i => decide (q i < 0)
      have hBox := mem_cutSignBox_of_abs_separation q δ Bheight hBound
      exact ⟨σ, q, hBox, (fun i => (cutSignBox_strict_signs hδ hBox i).1),
        (fun i => (cutSignBox_strict_signs hδ hBox i).2), fun _ => rfl⟩
    · let σ : Fin (d + 1) → Bool := fun _ => true
      let q' : Fin (d + 1) → ℝ := fun _ => -δ
      have hBox : q' ∈ cutSignBox σ δ Bheight := by
        intro i _
        simpa only [q', σ, if_true, Set.mem_Icc, neg_le_neg_iff] using
          (show δ ≤ Bheight ∧ δ ≤ δ from ⟨hδB, le_rfl⟩)
      refine ⟨σ, q', hBox, fun i => ?_, fun i => ?_, fun F =>
        all_negative_cutFaceFlagPoints_independent_of_heights F b q q'⟩
      · simp [σ, hNeg i]
      · simp [σ, not_lt_of_ge (hNeg i).le]
  obtain ⟨σ, q', hBox, hn, hp, hEq⟩ := hParam
  obtain ⟨F, hF⟩ := actual_exposed_cut_faceFlag_has_labels b σ q hn hp G hStrict hNonempty hFaces
  have hcenter : (fun j => canonicalCutFaceCentroid (G j)) = cutFaceFlagPoints σ F b q :=
    funext fun j => (hF j).2
  rw [hcenter, hEq F]
  exact hFlags b hb σ q' hBox F

end RitzMain.Geometry.SmoothCut
