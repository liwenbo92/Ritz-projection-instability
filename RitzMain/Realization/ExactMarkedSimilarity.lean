import RitzMain.Realization.ExactOrderedBackground
import RitzMain.Realization.StageRetainedComparison
import RitzMain.Geometry.PhysicalSimilarityInradius

/-! Physical positive similarities of the one fixed macro template. -/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar
open scoped Pointwise

variable {m : ℕ}

def markedTemplateCenter (b : AffineBasis (Fin ((m + 1) + 1)) ℝ (E (m + 1)))
    (N : ℕ) : E (m + 1) :=
  b 0 + (N : ℝ)⁻¹ • (simplexHostCenter b - b 0)

theorem markedTemplate_apply_centered_vertex
    (b : AffineBasis (Fin ((m + 1) + 1)) ℝ (E (m + 1))) (N : ℕ) (hN : 0 < N)
    (i : Fin ((m + 1) + 1)) :
    physicalSectionScale (markedTemplateCenter b N) (N : ℝ)⁻¹ (centeredMacroBasis b i) =
      markedMacroCellBasis b N hN i := by
  rw [physicalSectionScale, markedTemplateCenter, centeredMacroBasis_apply, markedMacroCellBasis_apply]
  module

theorem markedTemplate_image_range
    (b : AffineBasis (Fin ((m + 1) + 1)) ℝ (E (m + 1))) (N : ℕ) (hN : 0 < N) :
    physicalSectionScale (markedTemplateCenter b N) (N : ℝ)⁻¹ '' range (centeredMacroBasis b) =
      range (markedMacroCellBasis b N hN) := by
  rw [← range_comp]
  congr 1
  funext i
  exact markedTemplate_apply_centered_vertex b N hN i

theorem markedTemplate_image_hull
    (b : AffineBasis (Fin ((m + 1) + 1)) ℝ (E (m + 1))) (N : ℕ) (hN : 0 < N) :
    physicalSectionScale (markedTemplateCenter b N) (N : ℝ)⁻¹ ''
        convexHull ℝ (simplexCenteredVertices b : Set (E (m + 1))) =
      affineBasisHull (markedMacroCellBasis b N hN) := by
  rw [← centeredMacroBasis_hull, ← affineBasisHull,
    physicalSectionScale_image_affineBasisHull, markedTemplate_image_range]
  rfl

theorem markedTemplate_boundary_image
    (b : AffineBasis (Fin ((m + 1) + 1)) ℝ (E (m + 1))) (N : ℕ) (hN : 0 < N) :
    physicalPlacedStageComplex (simplexBoundaryComplex (centeredMacroBasis b))
        (markedTemplateCenter b N) (N : ℝ)⁻¹ (markedMacroScale_pos N hN) =
      simplexBoundaryComplex (markedMacroCellBasis b N hN) := by
  let c := markedTemplateCenter b N
  let H := (N : ℝ)⁻¹
  let hH : 0 < H := markedMacroScale_pos N hN
  let e := physicalSectionScaleEmbedding c H hH
  let T := ((Homeomorph.smulOfNeZero H hH.ne').trans (Homeomorph.addLeft c)).toEquiv
  have hV : (basisCellVertices (centeredMacroBasis b)).map e =
      basisCellVertices (markedMacroCellBasis b N hN) := by
    apply Finset.coe_injective
    rw [Finset.coe_map, coe_basisCellVertices, coe_basisCellVertices]
    exact markedTemplate_image_range b N hN
  ext t
  change t ∈ (physicalPlacedStageComplex (simplexBoundaryComplex (centeredMacroBasis b))
    c H hH).faces ↔ t ∈ (simplexBoundaryComplex (markedMacroCellBasis b N hN)).faces
  rw [physicalPlacedStageComplex_faces]
  change t ∈ Finset.map e '' (simplexBoundaryComplex (centeredMacroBasis b)).faces ↔ _
  rw [simplexBoundaryComplex_mem_faces]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hsne, hsub, hneq⟩ := (simplexBoundaryComplex_mem_faces _ _).mp hs
    refine ⟨hsne.map, ?_, ?_⟩
    · rw [← hV]
      exact Finset.map_subset_map.mpr hsub
    · intro he
      exact hneq (Finset.map_injective e (he.trans hV.symm))
  · rintro ⟨htne, hsub, hneq⟩
    let u := t.map T.symm.toEmbedding
    have hu : u.map e = t := by
      change (t.map T.symm.toEmbedding).map T.toEmbedding = t
      rw [Finset.map_map]
      have he : T.symm.toEmbedding.trans T.toEmbedding = Function.Embedding.refl _ := by
        apply Function.Embedding.ext
        intro x
        exact T.apply_symm_apply x
      rw [he, Finset.map_refl]
    refine ⟨u, (simplexBoundaryComplex_mem_faces _ _).mpr ⟨htne.map, ?_, ?_⟩, hu⟩
    · apply Finset.map_subset_map.mp
      rw [hu, hV]
      exact hsub
    · intro he
      exact hneq (by rw [← hu, he, hV])

theorem physicalPlacedStageComplex_after_scalar
    (K : _root_.Geometry.SimplicialComplex ℝ (E (m + 1))) (c : E (m + 1))
    (H ρ : ℝ) (hH : 0 < H) (hρ : 0 < ρ) :
    physicalPlacedStageComplex (scalarBoundaryComplex K ρ hρ.ne') c H hH =
      physicalPlacedStageComplex K c (H * ρ) (mul_pos hH hρ) := by
  have he : (physicalSectionScaleAffine c H).comp (scalarBoundaryMap ρ) =
      physicalSectionScaleAffine c (H * ρ) := by
    ext x
    rw [AffineMap.comp_apply, scalarBoundaryMap_apply, physicalSectionScaleAffine_apply,
      physicalSectionScaleAffine_apply, physicalSectionScale, physicalSectionScale, smul_smul]
  unfold physicalPlacedStageComplex scalarBoundaryComplex
  rw [simplicialComplexAffineImage_comp]
  ext s
  simp only [simplicialComplexAffineImage_faces, he]

theorem physicalSectionScale_image_scaledBody (c : E (m + 1)) (H ρ : ℝ)
    (P : Set (E (m + 1))) :
    physicalSectionScale c H '' (ρ • P) = physicalSectionScale c (H * ρ) '' P := by
  rw [← Set.image_smul, Set.image_image]
  congr 1
  funext x
  simp only [physicalSectionScale, smul_smul]

theorem physicalPlacedStageComplex_fullFace_hull
    (K : _root_.Geometry.SimplicialComplex ℝ (E (m + 1))) (c : E (m + 1)) (H : ℝ) (hH : 0 < H)
    (s : Finset (E (m + 1))) (hs : s ∈ (physicalPlacedStageComplex K c H hH).faces)
    (hcard : s.card = (m + 1) + 1) :
    ∃ t ∈ K.faces, t.card = (m + 1) + 1 ∧
      convexHull ℝ (s : Set (E (m + 1))) =
        physicalSectionScale c H '' convexHull ℝ (t : Set (E (m + 1))) := by
  rw [physicalPlacedStageComplex_faces] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  refine ⟨t, ht, ?_, ?_⟩
  · simpa only [Finset.card_map] using hcard
  · rw [Finset.coe_map]
    exact (AffineMap.image_convexHull (physicalSectionScaleAffine c H) _).symm

theorem physicalPlacedStageComplex_fullFace_bounds
    (K : _root_.Geometry.SimplicialComplex ℝ (E (m + 1))) (c : E (m + 1)) (H : ℝ) (hH : 0 < H)
    {a b κ : ℝ} (hdiam : fullFacePhysicalDiamBounds K a b) (hshape : fullFacePhysicalShapeBound (m + 1) K κ) :
    fullFacePhysicalDiamBounds (physicalPlacedStageComplex K c H hH) (H * a) (H * b) ∧
      fullFacePhysicalShapeBound (m + 1) (physicalPlacedStageComplex K c H hH) κ := by
  letI : Nonempty (Fin (m + 1)) := ⟨0⟩
  letI : Nontrivial (E (m + 1)) := inferInstance
  constructor
  · intro s hs hcard
    obtain ⟨t, ht, htc, hHull⟩ := physicalPlacedStageComplex_fullFace_hull K c H hH s hs hcard
    rw [hHull]
    simp only [physicalSectionScale, diam_similarity _ c H hH]
    exact ⟨mul_le_mul_of_nonneg_left (hdiam t ht htc).1 hH.le,
      mul_le_mul_of_nonneg_left (hdiam t ht htc).2 hH.le⟩
  · intro s hs hcard
    obtain ⟨t, ht, htc, hHull⟩ := physicalPlacedStageComplex_fullFace_hull K c H hH s hs hcard
    rw [hHull]
    have hne : (convexHull ℝ (t : Set (E (m + 1)))).Nonempty := by
      obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces ht
      exact ⟨z, subset_convexHull ℝ _ hz⟩
    obtain ⟨hp, he⟩ := physical_shape_ratio_similarity hne
      (t.finite_toSet.isCompact_convexHull ℝ).isBounded (hshape t ht htc).1 c H hH
    exact ⟨hp, he.le.trans (hshape t ht htc).2⟩

end RitzMain.Geometry.OrderedRefinement
