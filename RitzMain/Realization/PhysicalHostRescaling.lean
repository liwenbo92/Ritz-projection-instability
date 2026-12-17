import RitzMain.Realization.NormalizedHostCollarFamily
import RitzMain.Realization.StageRetainedComparison
import RitzMain.Geometry.PhysicalSimilarityInradius
import RitzMain.Geometry.FiniteComplexPhysicalShape

/-! Undo centering and normalization by the single physical positive similarity. -/

set_option autoImplicit false
open Set Metric
open scoped Classical Pointwise
noncomputable section

namespace RitzMain.Geometry.Collar
open RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement

variable {d : ℕ}

def normalizedHostBasis (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (H : ℝ) (hH : 0 < H) :
    AffineBasis (Fin (d + 1)) ℝ (E d) := by
  let q : Fin (d + 1) → E d := fun i => H⁻¹ • (b i - simplexHostCenter b)
  have h := (centeredMacroBasis b).ind.map'
    (scalarBoundaryMap H⁻¹) (scalarBoundaryMap_injective H⁻¹ (inv_ne_zero hH.ne'))
  have hi : AffineIndependent ℝ q := by
    simpa only [q, Function.comp_def, scalarBoundaryMap_apply, centeredMacroBasis_apply] using h
  exact ⟨q, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

theorem normalizedHostBasis_apply (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (H : ℝ) (hH : 0 < H)
    (i : Fin (d + 1)) : normalizedHostBasis b H hH i = H⁻¹ • (b i - simplexHostCenter b) := rfl

theorem normalizedHostBasis_sum (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (H : ℝ) (hH : 0 < H) :
    (∑ i, normalizedHostBasis b H hH i) = 0 := by
  simp only [normalizedHostBasis_apply, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, simplexHostCenter, tuple_centroid_eq_average, smul_smul]
  rw [mul_inv_cancel₀ (by positivity : (Fintype.card (Fin (d + 1)) : ℝ) ≠ 0), one_smul, sub_self, smul_zero]

theorem physicalSectionScale_normalizedHostBasis (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (H : ℝ) (hH : 0 < H) (i : Fin (d + 1)) :
    physicalSectionScale (simplexHostCenter b) H (normalizedHostBasis b H hH i) = b i := by
  rw [physicalSectionScale, normalizedHostBasis_apply, smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
  abel

theorem physicalSectionScale_normalizedHostHull (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (H : ℝ) (hH : 0 < H) :
    physicalSectionScale (simplexHostCenter b) H '' affineBasisHull (normalizedHostBasis b H hH) =
      affineBasisHull b := by
  rw [physicalSectionScale_image_affineBasisHull, ← range_comp]
  have h : physicalSectionScale (simplexHostCenter b) H ∘ normalizedHostBasis b H hH = b :=
    funext (physicalSectionScale_normalizedHostBasis b H hH)
  rw [h]
  rfl

theorem normalizedHostBasis_admits [NeZero d]
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (H : ℝ) (hH : 0 < H) {b₀ r₀ : ℝ}
    (hdiam : Metric.diam (affineBasisHull b) ≤ b₀ * H)
    (hrad : r₀ * H ≤ physicalInradius (affineBasisHull b)) :
    Metric.diam (affineBasisHull (normalizedHostBasis b H hH)) ≤ b₀ ∧
      r₀ ≤ physicalInradius (affineBasisHull (normalizedHostBasis b H hH)) := by
  let S := affineBasisHull (normalizedHostBasis b H hH)
  have hne : S.Nonempty := (affineBasisHull_interior_nonempty _).mono interior_subset
  have hbd : Bornology.IsBounded S := (affineBasisHull_isCompact _).isBounded
  have hScale := physicalSectionScale_normalizedHostHull b H hH
  change physicalSectionScale (simplexHostCenter b) H '' S = _ at hScale
  rw [← hScale] at hdiam hrad
  change Metric.diam ((fun x : E d => simplexHostCenter b + H • x) '' S) ≤ b₀ * H at hdiam
  change r₀ * H ≤ physicalInradius ((fun x : E d => simplexHostCenter b + H • x) '' S) at hrad
  rw [diam_similarity S _ H hH] at hdiam
  rw [physicalInradius_similarity hne hbd _ H hH] at hrad
  exact ⟨le_of_mul_le_mul_left (by simpa only [mul_comm b₀ H] using hdiam) hH,
    le_of_mul_le_mul_left (by simpa only [mul_comm r₀ H] using hrad) hH⟩

variable {m : ℕ}
local notation "e" => E (m + 1)
local notation "Complex" => _root_.Geometry.SimplicialComplex ℝ e

theorem physicalSectionScale_image_frontier (c : e) (H : ℝ) (hH : 0 < H) (S : Set e) :
    physicalSectionScale c H '' frontier S = frontier (physicalSectionScale c H '' S) :=
  ((Homeomorph.smulOfNeZero H hH.ne').trans (Homeomorph.addLeft c)).image_frontier S

theorem physicalSectionScale_image_scaledBody_generic (c : e) (H ρ : ℝ) (S : Set e) :
    physicalSectionScale c H '' (ρ • S) = physicalSectionScale c (H * ρ) '' S := by
  rw [← Set.image_smul, Set.image_image]
  congr 1
  funext x
  simp only [physicalSectionScale, smul_smul]

theorem physicalPlacedStageComplex_after_scalar_generic
    (K : Complex) (c : e) (H ρ : ℝ) (hH : 0 < H) (hρ : 0 < ρ) :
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

theorem physicalPlacedStageComplex_normalizedHostBoundary
    (b : AffineBasis (Fin ((m + 1) + 1)) ℝ e) (H : ℝ) (hH : 0 < H) :
    physicalPlacedStageComplex (simplexBoundaryComplex (normalizedHostBasis b H hH))
      (simplexHostCenter b) H hH = simplexBoundaryComplex b := by
  let c := simplexHostCenter b
  let f : e ≃ₜ e := (Homeomorph.smulOfNeZero H hH.ne').trans (Homeomorph.addLeft c)
  let emb := physicalSectionScaleEmbedding c H hH
  have himage (s : Finset e) : s.map emb = s.image f := by
    apply Finset.coe_injective
    rw [Finset.coe_map, Finset.coe_image]
    rfl
  apply _root_.Geometry.SimplicialComplex.ext
  rw [physicalPlacedStageComplex_faces]
  change (fun s : Finset e => s.map emb) '' (simplexBoundaryComplex (normalizedHostBasis b H hH)).faces = _
  simp only [himage]
  exact simplexBoundaryFaces_image (normalizedHostBasis b H hH) b f
    (physicalSectionScale_normalizedHostBasis b H hH)

theorem physicalPlacedStageComplex_mono_generic {K L : Complex} (hKL : K ≤ L)
    (c : e) (H : ℝ) (hH : 0 < H) :
    physicalPlacedStageComplex K c H hH ≤ physicalPlacedStageComplex L c H hH := by
  intro s hs
  change s ∈ (physicalPlacedStageComplex L c H hH).faces
  change s ∈ (physicalPlacedStageComplex K c H hH).faces at hs
  rw [physicalPlacedStageComplex_faces] at hs ⊢
  exact Set.image_mono hKL hs

theorem physicalPlacedStageComplex_preimage_fullFace
    (K : Complex) (c : e) (H : ℝ) (hH : 0 < H) {s : Finset e}
    (hs : s ∈ (physicalPlacedStageComplex K c H hH).faces) (hcard : s.card = (m + 1) + 1) :
    ∃ t ∈ K.faces, t.card = (m + 1) + 1 ∧
      convexHull ℝ (s : Set e) = physicalSectionScale c H '' convexHull ℝ (t : Set e) := by
  rw [physicalPlacedStageComplex_faces] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  refine ⟨t, ht, ?_, ?_⟩
  · simpa only [Finset.card_map] using hcard
  · rw [Finset.coe_map]
    exact (AffineMap.image_convexHull (physicalSectionScaleAffine c H) _).symm

theorem physicalPlacedStageComplex_scaled_fullFace_bounds
    (K : Complex) (c : e) (H : ℝ) (hH : 0 < H) {a b κ : ℝ}
    (hdiam : ∀ s ∈ K.faces, s.card = (m + 1) + 1 →
      a ≤ Metric.diam (convexHull ℝ (s : Set e)) ∧ Metric.diam (convexHull ℝ (s : Set e)) ≤ b)
    (hshape : fullFacePhysicalShapeBound (m + 1) K κ) :
    (∀ s ∈ (physicalPlacedStageComplex K c H hH).faces, s.card = (m + 1) + 1 →
      H * a ≤ Metric.diam (convexHull ℝ (s : Set e)) ∧ Metric.diam (convexHull ℝ (s : Set e)) ≤ H * b) ∧
      fullFacePhysicalShapeBound (m + 1) (physicalPlacedStageComplex K c H hH) κ := by
  constructor
  · intro s hs hcard
    obtain ⟨t, ht, htc, hHull⟩ := physicalPlacedStageComplex_preimage_fullFace K c H hH hs hcard
    rw [hHull]
    simp only [physicalSectionScale, diam_similarity _ c H hH]
    exact ⟨mul_le_mul_of_nonneg_left (hdiam t ht htc).1 hH.le,
      mul_le_mul_of_nonneg_left (hdiam t ht htc).2 hH.le⟩
  · intro s hs hcard
    obtain ⟨t, ht, htc, hHull⟩ := physicalPlacedStageComplex_preimage_fullFace K c H hH hs hcard
    rw [hHull]
    have hne : (convexHull ℝ (t : Set e)).Nonempty := by
      obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces ht
      exact ⟨z, subset_convexHull ℝ _ hz⟩
    obtain ⟨hp, he⟩ := physical_shape_ratio_similarity hne
      (t.finite_toSet.isCompact_convexHull ℝ).isBounded (hshape t ht htc).1 c H hH
    exact ⟨hp, he.le.trans (hshape t ht htc).2⟩

end RitzMain.Geometry.Collar
