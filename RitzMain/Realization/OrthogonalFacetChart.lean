import RitzMain.Interface.Facet.TestFacetTrace
import RitzMain.Analysis.BarycentricStiffness
import RitzMain.Suspension.SuspensionEnergyNormalization

/-!
An actual codimension-one simplex can be written as a flat orthogonal
chart, with its tangential vertices forming an affine basis. The chart
uses the affine span's vector space and its one-dimensional orthogonal
complement.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open Set Module

variable {m : ℕ}

def facetParamAffine (e : FacetAmbient m ≃ₗᵢ[ℝ] E (m + 1))
    (c : E (m + 1)) (H : ℝ) : FacetBase m →ᵃ[ℝ] E (m + 1) :=
  let i := (WithLp.linearEquiv 2 ℝ (FacetBase m × ℝ)).symm.toLinearMap.comp
    (LinearMap.inl ℝ (FacetBase m) ℝ)
  AffineMap.const ℝ _ c + (H • (e.toLinearEquiv.toLinearMap.comp i)).toAffineMap

theorem facetParamAffine_apply (e : FacetAmbient m ≃ₗᵢ[ℝ] E (m + 1))
    (c : E (m + 1)) (H : ℝ) (x : FacetBase m) :
    facetParamAffine e c H x = facetParam e c H x := by
  change c + H • e (WithLp.toLp 2 (x, (0 : ℝ))) = c + e (H • WithLp.toLp 2 (x, (0 : ℝ)))
  rw [map_smul]

structure OrthogonalFacetChart (p : Fin (m + 1) → E (m + 1)) where
  orthogonal : FacetAmbient m ≃ₗᵢ[ℝ] E (m + 1)
  tangential : AffineBasis (Fin (m + 1)) ℝ (FacetBase m)
  vertex_offset : ∀ i, orthogonal (WithLp.toLp 2 (tangential i, (0 : ℝ))) = p i - p 0

def orthogonalFacetChart (p : Fin (m + 1) → E (m + 1))
    (hp : AffineIndependent ℝ p) : OrthogonalFacetChart p := by
  let K := vectorSpan ℝ (range p)
  have hK : finrank ℝ K = m := hp.finrank_vectorSpan (by simp)
  have hN : finrank ℝ Kᗮ = 1 := by
    have h := K.finrank_add_finrank_orthogonal
    rw [hK, finrank_euclideanSpace_fin] at h
    omega
  let b : OrthonormalBasis (Fin m) ℝ K :=
    (stdOrthonormalBasis ℝ K).reindex (finCongr hK)
  let bN : OrthonormalBasis (Fin 1) ℝ Kᗮ :=
    (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hN)
  let n : Kᗮ ≃ₗᵢ[ℝ] ℝ := bN.repr.trans RitzMain.Analysis.coneFinOneToReal
  let e : FacetAmbient m ≃ₗᵢ[ℝ] E (m + 1) :=
    (LinearIsometryEquiv.withLpProdCongr 2 b.repr.symm n.symm).trans
      K.orthogonalDecomposition.symm
  let z : Fin (m + 1) → K := fun j => ⟨p j - p 0,
    vsub_mem_vectorSpan ℝ (mem_range_self j) (mem_range_self 0)⟩
  let q : Fin (m + 1) → FacetBase m := fun j => b.repr (z j)
  have hoff (j : Fin (m + 1)) :
      e (WithLp.toLp 2 (q j, (0 : ℝ))) = p j - p 0 := by
    change K.orthogonalDecomposition.symm
      (WithLp.toLp 2 (b.repr.symm (b.repr (z j)), n.symm 0)) = p j - p 0
    simp only [LinearIsometryEquiv.symm_apply_apply, map_zero,
      Submodule.orthogonalDecomposition_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      Submodule.coe_zero, add_zero]
    rfl
  have hpull : (facetParamAffine e (p 0) 1 : FacetBase m → E (m + 1)) ∘ q = p := by
    funext j
    rw [Function.comp_apply, facetParamAffine_apply, facetParam, one_smul, hoff]
    abel
  have hq : AffineIndependent ℝ q :=
    AffineIndependent.of_comp (facetParamAffine e (p 0) 1) (hpull.symm ▸ hp)
  let a : AffineBasis (Fin (m + 1)) ℝ (FacetBase m) :=
    ⟨q, hq, hq.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  exact ⟨e, a, hoff⟩

theorem OrthogonalFacetChart.vertex_scaled {p : Fin (m + 1) → E (m + 1)}
    (Q : OrthogonalFacetChart p) (c : E (m + 1)) (H : ℝ) (j : Fin (m + 1)) :
    facetParam Q.orthogonal (c + H • p 0) H (Q.tangential j) = c + H • p j := by
  rw [facetParam, map_smul, Q.vertex_offset, smul_sub]
  abel

private def scaledTranslateAffine (c : E (m + 1)) (H : ℝ) : E (m + 1) →ᵃ[ℝ] E (m + 1) :=
  AffineMap.const ℝ _ c + (H • (LinearMap.id : E (m + 1) →ₗ[ℝ] E (m + 1))).toAffineMap

private theorem scaledTranslateAffine_apply (c : E (m + 1)) (H : ℝ) (x : E (m + 1)) :
    scaledTranslateAffine c H x = c + H • x := rfl

theorem OrthogonalFacetChart.hull_image {p : Fin (m + 1) → E (m + 1)}
    (Q : OrthogonalFacetChart p) (c : E (m + 1)) (H : ℝ) :
    facetParam Q.orthogonal (c + H • p 0) H '' affineBasisHull Q.tangential =
      (fun x => c + H • x) '' convexHull ℝ (range p) := by
  have hL : (facetParamAffine Q.orthogonal (c + H • p 0) H : FacetBase m → E (m + 1)) =
      facetParam Q.orthogonal (c + H • p 0) H := funext (facetParamAffine_apply _ _ _)
  have hR : (scaledTranslateAffine c H : E (m + 1) → E (m + 1)) =
      fun x => c + H • x := funext (scaledTranslateAffine_apply _ _)
  have hcom :
      (facetParamAffine Q.orthogonal (c + H • p 0) H : FacetBase m → E (m + 1)) ∘ Q.tangential =
        (scaledTranslateAffine c H : E (m + 1) → E (m + 1)) ∘ p := by
    funext j
    simp only [Function.comp_apply, facetParamAffine_apply, scaledTranslateAffine_apply]
    exact Q.vertex_scaled c H j
  rw [← hL, ← hR, affineBasisHull, AffineMap.image_convexHull, AffineMap.image_convexHull,
    ← range_comp, ← range_comp, hcom]

end RitzMain.Analysis.Sobolev
