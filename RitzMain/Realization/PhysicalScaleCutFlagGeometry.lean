import RitzMain.Realization.CenteredCutGeometry
import RitzMain.Realization.CutSimilarityCovariance

/-!
Physical-scale shape for every actual sign-separated cut-cell centroid flag.
The original physical cell bounds normalize by their actual mesh scale, the
cut uses actual nodal heights, and the canonical centroid construction
commutes with the returning positive similarity.
-/

noncomputable section
set_option autoImplicit false
open Set Metric Finset
open scoped BigOperators Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Geometry.AffineInterpolation (nodal)

/-- Actual Euclidean shape bounds, with constants fixed before every scale,
physical host simplex, nodal height vector and physical exposed face flag. -/
theorem exists_uniform_physical_cut_centroid_geometry
    (d : ℕ) [NeZero d] (Bdiam r₀ δ Bheight : ℝ) (hBdiam : 0 < Bdiam) (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hδB : δ ≤ Bheight) :
    ∃ a B' κ : ℝ, 0 < a ∧ 0 < B' ∧ 0 < κ ∧
      ∀ (H : ℝ), 0 < H → ∀ b : AffineBasis (Fin (d + 1)) ℝ (CutEuclidean d),
        diam (convexHull ℝ (range b)) ≤ Bdiam * H →
        r₀ * H ≤ physicalInradius (convexHull ℝ (range b)) →
        (let T := convexHull ℝ (range b)
         a * H ≤ diam T ∧ diam T ≤ B' * H ∧ a * H ≤ physicalInradius T ∧
           0 < physicalInradius T ∧ diam T / physicalInradius T ≤ κ) ∧
        ∀ q : Fin (d + 1) → ℝ,
          ((∀ i, δ * H ≤ |q i| ∧ |q i| ≤ Bheight * H) ∨ (∀ i, q i < 0)) →
          ∀ G : Fin (d + 1) → Set (CutEuclidean d), StrictMono G → (∀ j, (G j).Nonempty) →
            (∀ j, IsExposed ℝ (affineCutBody (basisCellVertices b) (nodal b q)) (G j)) →
            let T := convexHull ℝ (range (fun j => canonicalCutFaceCentroid (G j)))
            a * H ≤ diam T ∧ diam T ≤ B' * H ∧ a * H ≤ physicalInradius T ∧
              0 < physicalInradius T ∧ diam T / physicalInradius T ≤ κ := by
  obtain ⟨a, ha, hGeo⟩ := exists_uniform_centered_actual_cut_centroid_geometry
    d Bdiam r₀ δ Bheight hBdiam hr₀ hδ hδB
  let B' := 2 * Bdiam
  let κ := B' / a
  refine ⟨a, B', κ, ha, by dsimp [B']; positivity, by dsimp [κ, B']; positivity, ?_⟩
  intro H hH b hDiam hRadius
  let c := Finset.univ.centroid ℝ b
  let f := cutPhysicalSimilarity c H hH
  have hf : (fun x : CutEuclidean d => c + H • x) = (f : CutEuclidean d → CutEuclidean d) :=
    funext fun x => (cutPhysicalSimilarity_apply c H hH x).symm
  let b' := normalizedCutHost b H hH
  let S := convexHull ℝ (range b')
  let T := convexHull ℝ (range b)
  have hVertex (i : Fin (d + 1)) : f (b' i) = b i := cutPhysicalSimilarity_normalizedCutHost b H hH i
  have hHull : f '' S = T := by
    change f.toAffineMap '' convexHull ℝ (range b') = T
    rw [f.toAffineMap.image_convexHull, ← range_comp]
    exact congrArg (convexHull ℝ ∘ range) (funext hVertex)
  have hSnonempty : S.Nonempty := ⟨b' 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
  have hSbounded : Bornology.IsBounded S := ((finite_range b').isCompact_convexHull ℝ).isBounded
  have hDiamScale : diam T = H * diam S := by
    rw [← hHull]
    simpa only [hf] using diam_similarity S c H hH
  have hRadiusScale : physicalInradius T = H * physicalInradius S := by
    rw [← hHull]
    simpa only [hf] using physicalInradius_similarity hSnonempty hSbounded c H hH
  have hDiamN : diam S ≤ Bdiam := by
    apply (mul_le_mul_iff_right₀ hH).mp
    rw [← hDiamScale, mul_comm H Bdiam]
    exact hDiam
  have hRadiusN : r₀ ≤ physicalInradius S := by
    apply (mul_le_mul_iff_right₀ hH).mp
    rw [← hRadiusScale, mul_comm H r₀]
    exact hRadius
  obtain ⟨hOrig, hFlags⟩ := hGeo b' (normalizedCutHost_sum_zero b H hH) hDiamN hRadiusN
  have hPhysical (p : Fin (d + 1) → CutEuclidean d) (hp : CutTupleGeometry a B' p)
      (U : Set (CutEuclidean d)) (hU : f '' convexHull ℝ (range p) = U) :
      a * H ≤ diam U ∧ diam U ≤ B' * H ∧ a * H ≤ physicalInradius U ∧
        0 < physicalInradius U ∧ diam U / physicalInradius U ≤ κ := by
    have h := cutTupleGeometry_similarity_bounds p ha hp c H hH
    dsimp only at h
    rw [hf, hU] at h
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hH.le).trans h.1,
      h.2.1, h.2.2.1, (mul_pos ha hH).trans_le h.2.2.1, h.2.2.2⟩
  refine ⟨hPhysical b' hOrig T hHull, ?_⟩
  intro q hHeight G hStrict hNonempty hFace
  let q' : Fin (d + 1) → ℝ := fun i => q i / H
  have hqMul (i : Fin (d + 1)) : q i = H * q' i := by
    dsimp only [q']
    rw [mul_comm H, div_mul_cancel₀ _ hH.ne']
  have hqN : (∀ i, δ ≤ |q' i| ∧ |q' i| ≤ Bheight) ∨ (∀ i, q' i < 0) := by
    rcases hHeight with hb | hn
    · left
      intro i
      rw [show q' i = q i / H from rfl, abs_div, abs_of_pos hH]
      exact ⟨(le_div_iff₀ hH).mpr (hb i).1, (div_le_iff₀ hH).mpr (hb i).2⟩
    · exact Or.inr fun i => div_neg_of_neg_of_pos (hn i) hH
  have hqNz (i : Fin (d + 1)) : q' i ≠ 0 := by
    intro hi
    rcases hqN with hb | hn
    · have h := (hb i).1
      rw [hi, abs_zero] at h
      exact (not_le_of_gt hδ) h
    · exact (hn i).ne hi
  let G' (i : Fin (d + 1)) : Set (CutEuclidean d) := f ⁻¹' G i
  have hGImg (i : Fin (d + 1)) : f '' G' i = G i := f.toEquiv.image_preimage (G i)
  have hStrict' : StrictMono G' := by
    intro i j hij
    refine Set.ssubset_iff_subset_ne.mpr ⟨preimage_mono (hStrict.monotone hij.le), ?_⟩
    intro he
    exact (hStrict hij).ne ((hGImg i).symm.trans ((congrArg (fun R : Set (CutEuclidean d) => f '' R) he).trans (hGImg j)))
  have hNe' (i : Fin (d + 1)) : (G' i).Nonempty := by
    obtain ⟨x, hx⟩ := hNonempty i
    have h := (hGImg i).symm ▸ hx
    obtain ⟨y, hy, _⟩ := h
    exact ⟨y, hy⟩
  have hCut := affineCutBody_image_of_matching_basis_positive_heights b b' f hVertex H hH q q' hqMul
  have hFace' (i : Fin (d + 1)) : IsExposed ℝ (affineCutBody (basisCellVertices b') (nodal b' q')) (G' i) :=
    isExposed_affine_preimage_of_image_eq f.toAffineMap f.injective hCut (hFace i)
  have hCentroid (i : Fin (d + 1)) :
      f (canonicalCutFaceCentroid (G' i)) = canonicalCutFaceCentroid (G i) := by
    obtain ⟨hFinite, hNonempty⟩ := cutFaceExposedVertices_finite_nonempty b' q' hqNz (hFace' i) (hNe' i)
    rw [← canonicalCutFaceCentroid_image_affineEquiv f (G' i) hFinite hNonempty, hGImg i]
  let p := fun j => canonicalCutFaceCentroid (G' j)
  have hChildHull : f '' convexHull ℝ (range p) =
      convexHull ℝ (range (fun j => canonicalCutFaceCentroid (G j))) := by
    change f.toAffineMap '' convexHull ℝ (range p) = _
    rw [f.toAffineMap.image_convexHull, ← range_comp]
    exact congrArg (convexHull ℝ ∘ range) (funext hCentroid)
  exact hPhysical p (hFlags q' hqN G' hStrict' hNe' hFace') _ hChildHull

end RitzMain.Geometry.SmoothCut
