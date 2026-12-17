import RitzMain.Realization.ActualCutFlagGeometry
import RitzMain.Geometry.RelativeConeSimplicialComplex
import RitzMain.Geometry.InterpolationScaling

/-!
Physical normalization by a positive similarity preserves the actual cut
body, all exposed face flags and the canonical centroids. The affine nodal
height transforms by a positive common scalar, preserving the halfspace.
-/

noncomputable section
set_option autoImplicit false
open Set Finset
open scoped BigOperators Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Geometry.AffineInterpolation (nodal nodal_vertex scaledTranslatedBasis scaledTranslatedBasis_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ}

/-- The actual physical similarity with scale H and translation c. -/
def cutPhysicalSimilarity (c : E) (H : ℝ) (hH : 0 < H) : E ≃ᵃ[ℝ] E :=
  (AffineEquiv.homothetyUnitsMulHom (0 : E) (Units.mk0 H hH.ne')).trans (AffineEquiv.constVAdd ℝ E c)

@[simp] theorem cutPhysicalSimilarity_apply (c : E) (H : ℝ) (hH : 0 < H) (x : E) :
    cutPhysicalSimilarity c H hH x = c + H • x := by
  simp [cutPhysicalSimilarity, AffineEquiv.trans_apply, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub]

/-- The physical affine basis centered at its actual vertex centroid and
normalized by the actual positive mesh scale. -/
def normalizedCutHost [FiniteDimensional ℝ E] (b : AffineBasis (Fin (d + 1)) ℝ E)
    (H : ℝ) (hH : 0 < H) : AffineBasis (Fin (d + 1)) ℝ E :=
  scaledTranslatedBasis ((-Finset.univ.centroid ℝ b) +ᵥ b) 0 H⁻¹ (inv_pos.mpr hH)

@[simp] theorem normalizedCutHost_apply [FiniteDimensional ℝ E]
    (b : AffineBasis (Fin (d + 1)) ℝ E) (H : ℝ) (hH : 0 < H) (i : Fin (d + 1)) :
    normalizedCutHost b H hH i = H⁻¹ • (b i - Finset.univ.centroid ℝ b) := by
  simp [normalizedCutHost, vadd_eq_add, sub_eq_add_neg, add_comm (b i)]

theorem normalizedCutHost_sum_zero [FiniteDimensional ℝ E]
    (b : AffineBasis (Fin (d + 1)) ℝ E) (H : ℝ) (hH : 0 < H) :
    (∑ i, normalizedCutHost b H hH i) = 0 := by
  let c := Finset.univ.centroid ℝ b
  let N := Fintype.card (Fin (d + 1))
  have hN : (N : ℝ) ≠ 0 := by dsimp [N]; positivity
  have hc : (N : ℝ) • c = ∑ i, b i := by
    rw [show c = Finset.univ.centroid ℝ b from rfl, tuple_centroid_eq_average,
      smul_smul, mul_inv_cancel₀ hN, one_smul]
  simp only [normalizedCutHost_apply, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hc, sub_self, smul_zero]

theorem cutPhysicalSimilarity_normalizedCutHost [FiniteDimensional ℝ E]
    (b : AffineBasis (Fin (d + 1)) ℝ E) (H : ℝ) (hH : 0 < H) (i : Fin (d + 1)) :
    cutPhysicalSimilarity (Finset.univ.centroid ℝ b) H hH (normalizedCutHost b H hH i) = b i := by
  rw [cutPhysicalSimilarity_apply, normalizedCutHost_apply, smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
  abel

theorem cutFaceExposedVertices_image_affineEquiv [FiniteDimensional ℝ E]
    (f : E ≃ᵃ[ℝ] E) (G : Set E) : cutFaceExposedVertices (f '' G) = f '' cutFaceExposedVertices G := by
  ext x
  obtain ⟨y, rfl⟩ := f.surjective x
  constructor
  · intro hy
    have hExp : IsExposed ℝ (f '' G) {f y} := hy
    have hPre := isExposed_affine_preimage_of_image_eq f.toAffineMap f.injective rfl hExp
    have he : f ⁻¹' {f y} = {y} := by
      ext z
      change f z = f y ↔ z = y
      exact f.injective.eq_iff
    change IsExposed ℝ G (f ⁻¹' {f y}) at hPre
    rw [he] at hPre
    exact ⟨y, hPre, rfl⟩
  · rintro ⟨z, hz, he⟩
    have heq := f.injective he
    subst z
    have hExp : IsExposed ℝ G {y} := hz
    have him := isExposed_image_affine_embedding f.toAffineMap f.injective hExp
    change IsExposed ℝ (f '' G) (f '' {y}) at him
    rw [Set.image_singleton] at him
    exact him

theorem canonicalCutFaceCentroid_image_affineEquiv [FiniteDimensional ℝ E]
    (f : E ≃ᵃ[ℝ] E) (G : Set E) (hF : (cutFaceExposedVertices G).Finite)
    (hne : (cutFaceExposedVertices G).Nonempty) :
    canonicalCutFaceCentroid (f '' G) = f (canonicalCutFaceCentroid G) := by
  have he := cutFaceExposedVertices_image_affineEquiv f G
  have hNew : (cutFaceExposedVertices (f '' G)).Finite := he.symm ▸ hF.image f
  have hFinset : hNew.toFinset = hF.toFinset.map f.toEquiv.toEmbedding := by
    apply Finset.coe_injective
    rw [hNew.coe_toFinset, Finset.coe_map]
    change cutFaceExposedVertices (f '' G) = f '' (hF.toFinset : Set E)
    rw [hF.coe_toFinset, he]
  have hneF : hF.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hF.mem_toFinset.mpr hx⟩
  rw [canonicalCutFaceCentroid, dif_pos hNew, canonicalCutFaceCentroid, dif_pos hF, hFinset, Finset.centroid_map]
  change hF.toFinset.centroid ℝ (f.toAffineMap ∘ id) = f.toAffineMap (hF.toFinset.centroid ℝ id)
  rw [Finset.centroid_def, Finset.centroid_def, hF.toFinset.map_affineCombination _ _
    (hF.toFinset.sum_centroidWeights_eq_one_of_nonempty ℝ hneF)]

theorem cutFaceExposedVertices_finite_nonempty
    (b : AffineBasis (Fin (d + 1)) ℝ E) (q : Fin (d + 1) → ℝ) (hnz : ∀ i, q i ≠ 0)
    {G : Set E} (hG : IsExposed ℝ (affineCutBody (basisCellVertices b) (nodal b q)) G)
    (hGne : G.Nonempty) : (cutFaceExposedVertices G).Finite ∧ (cutFaceExposedVertices G).Nonempty := by
  let σ : Fin (d + 1) → Bool := fun i => decide (q i < 0)
  have hn (i : Fin (d + 1)) : q i < 0 ↔ σ i = true := by simp [σ]
  have hp (i : Fin (d + 1)) : 0 < q i ↔ σ i = false := by
    simp only [σ, decide_eq_false_iff_not, not_lt]
    exact ⟨le_of_lt, fun h => h.lt_of_ne (hnz i).symm⟩
  obtain ⟨I, onCut, he⟩ := exposed_affineCutFace_exists_label b (nodal b q)
    (fun i => by rw [nodal_vertex]; exact hnz i) hG hGne
  have hV := cutFace_label_image_eq_exposed_vertices b σ q hn hp I onCut
  rw [← he] at hV
  refine ⟨hV ▸ (cutFaceLabels σ I onCut).finite_toSet.image (cutLabelPoint b q), ?_⟩
  by_contra hEmpty
  have hE := Set.not_nonempty_iff_eq_empty.mp hEmpty
  have hHull : G = convexHull ℝ (cutFaceExposedVertices G) :=
    he.trans ((labelledAffineCutFace_eq_hull b σ q hn hp I onCut).trans (congrArg (convexHull ℝ) hV))
  rw [hHull, hE, convexHull_empty] at hGne
  exact Set.not_nonempty_empty hGne

theorem affineCutBody_image_of_matching_basis_positive_heights
    (b b' : AffineBasis (Fin (d + 1)) ℝ E) (f : E ≃ᵃ[ℝ] E) (hb : ∀ i, f (b' i) = b i)
    (H : ℝ) (hH : 0 < H) (q q' : Fin (d + 1) → ℝ) (hq : ∀ i, q i = H * q' i) :
    f '' affineCutBody (basisCellVertices b') (nodal b' q') = affineCutBody (basisCellVertices b) (nodal b q) := by
  let S := convexHull ℝ (range b')
  let T := convexHull ℝ (range b)
  have hRange : f '' range b' = range b := by
    rw [← range_comp, show (f ∘ b' : Fin (d + 1) → E) = b from funext hb]
  have hS : f '' S = T := by
    change f.toAffineMap '' convexHull ℝ (range b') = T
    rw [f.toAffineMap.image_convexHull]
    exact congrArg (convexHull ℝ) hRange
  have hMap : (nodal b q).comp f.toAffineMap = H • nodal b' q' := by
    apply AffineMap.ext_on b'.tot
    rintro x ⟨i, rfl⟩
    change nodal b q (f (b' i)) = H * nodal b' q' (b' i)
    rw [hb i, nodal_vertex, nodal_vertex]
    exact hq i
  have hHeight (x : E) : nodal b q (f x) = H * nodal b' q' x := congrArg (fun a : E →ᵃ[ℝ] ℝ => a x) hMap
  ext x
  obtain ⟨y, rfl⟩ := f.surjective x
  rw [mem_image]
  constructor
  · rintro ⟨z, hz, he⟩
    have hzy := f.injective he
    subst z
    change f y ∈ convexHull ℝ (basisCellVertices b : Set E) ∧ nodal b q (f y) ≤ 0
    rw [coe_basisCellVertices, hHeight]
    have hyS : y ∈ S := by simpa only [S, coe_basisCellVertices] using hz.1
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hH.le hz.2⟩
    change f y ∈ T
    rw [← hS]
    exact mem_image_of_mem f hyS
  · intro hy
    have hyT : f y ∈ T := by simpa only [T, coe_basisCellVertices] using hy.1
    obtain ⟨z, hz, he⟩ := hS.symm ▸ hyT
    have hzy := f.injective he
    subst z
    have hq' : nodal b' q' y ≤ 0 := by
      have h := hy.2
      change nodal b q (f y) ≤ 0 at h
      rw [hHeight] at h
      exact nonpos_of_mul_nonpos_right h hH
    exact ⟨y, ⟨by simpa only [S, coe_basisCellVertices] using hz, hq'⟩, rfl⟩

end RitzMain.Geometry.SmoothCut
