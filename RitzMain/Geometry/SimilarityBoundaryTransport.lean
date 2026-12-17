import RitzMain.Geometry.SimplicialComplexAffineTransport
import RitzMain.Geometry.ExposedComplexGluing
import RitzMain.Geometry.ScalarPolytopeGeometry

/-!
Literal restriction, composition and inverse recovery for actual affine images
of geometric simplicial complexes. The scalar boundary construction is the
finite image under the genuine scalar linear map. Its exact boundary space
and original-face subordination are derived from the original complex data.
No physical energy invariance under a general affine map is asserted.
-/

set_option autoImplicit false
open Set
open scoped Pointwise Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem simplicialComplexAffineImage_restrict_image
    (K : _root_.Geometry.SimplicialComplex ℝ E) (f : E →ᵃ[ℝ] F)
    (hf : Function.Injective f) (S : Set E) :
    restrictComplex (simplicialComplexAffineImage K f hf) (f '' S) =
      simplicialComplexAffineImage (restrictComplex K S) f hf := by
  classical
  ext t
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hsImage⟩
    refine ⟨s, ⟨hs, ?_⟩, rfl⟩
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hsImage (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    exact hf hyx ▸ hy
  · rintro ⟨s, ⟨hs, hsS⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, hsS hx, rfl⟩

theorem simplicialComplexAffineImage_id (K : _root_.Geometry.SimplicialComplex ℝ E) :
    simplicialComplexAffineImage K (AffineMap.id ℝ E) Function.injective_id = K := by
  classical
  ext s
  constructor
  · rintro ⟨t, ht, hts⟩
    have htid : t.image (AffineMap.id ℝ E) = t := by simp
    change t.image (AffineMap.id ℝ E) = s at hts
    rw [htid] at hts
    exact hts ▸ ht
  · intro hs
    exact ⟨s, hs, by simp⟩

theorem simplicialComplexAffineImage_comp (K : _root_.Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
    (g : F →ᵃ[ℝ] G) (hg : Function.Injective g) :
    simplicialComplexAffineImage (simplicialComplexAffineImage K f hf) g hg =
      simplicialComplexAffineImage K (g.comp f) (hg.comp hf) := by
  classical
  have hcomp (s : Finset E) : (s.image f).image g = s.image (g.comp f) := by
    simp only [Finset.image_image, AffineMap.coe_comp]
  ext t
  constructor
  · rintro ⟨u, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, (hcomp s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.image f, ⟨s, hs, rfl⟩, hcomp s⟩

theorem simplicialComplexAffineImage_mono
    {K L : _root_.Geometry.SimplicialComplex ℝ E} (hKL : K ≤ L)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) :
    simplicialComplexAffineImage K f hf ≤ simplicialComplexAffineImage L f hf := by
  rintro _ ⟨s, hs, hst⟩
  exact ⟨s, hKL hs, hst⟩

/-- An actual affine equivalence followed by its inverse recovers every
original finite face, and hence the entire original complex literally. -/
theorem simplicialComplexAffineImage_equiv_symm
    (K : _root_.Geometry.SimplicialComplex ℝ E) (e : E ≃ᵃ[ℝ] F) :
    simplicialComplexAffineImage (simplicialComplexAffineImage K e.toAffineMap e.injective)
      e.symm.toAffineMap e.symm.injective = K := by
  classical
  have hrecover (s : Finset E) : (s.image e.toAffineMap).image e.symm.toAffineMap = s := by
    rw [Finset.image_image]
    have hfun : (e.symm.toAffineMap : F → E) ∘ (e.toAffineMap : E → F) = id := by
      funext x
      exact e.symm_apply_apply x
    rw [hfun, Finset.image_id]
  ext t
  constructor
  · rintro ⟨u, ⟨s, hs, rfl⟩, hst⟩
    change (s.image e.toAffineMap).image e.symm.toAffineMap = t at hst
    rw [hrecover] at hst
    exact hst ▸ hs
  · intro ht
    exact ⟨t.image e.toAffineMap, ⟨t, ht, rfl⟩, hrecover t⟩

theorem simplicialComplexAffineImage_equiv_symm_recovery
    (K : _root_.Geometry.SimplicialComplex ℝ F) (e : E ≃ᵃ[ℝ] F) :
    simplicialComplexAffineImage (simplicialComplexAffineImage K e.symm.toAffineMap e.symm.injective)
      e.toAffineMap e.injective = K := by
  have heq : e.symm.symm = e := by ext x; rfl
  simpa only [heq] using simplicialComplexAffineImage_equiv_symm K e.symm

/-- The actual scalar linear map, viewed as an affine map. -/
def scalarBoundaryMap (ρ : ℝ) : E →ᵃ[ℝ] E :=
  (ρ • (LinearMap.id : E →ₗ[ℝ] E)).toAffineMap

@[simp] theorem scalarBoundaryMap_apply (ρ : ℝ) (x : E) : scalarBoundaryMap ρ x = ρ • x := rfl

theorem scalarBoundaryMap_injective (ρ : ℝ) (hρ : ρ ≠ 0) :
    Function.Injective (scalarBoundaryMap ρ : E →ᵃ[ℝ] E) := by
  intro x y hxy
  have h := congrArg (fun z : E => ρ⁻¹ • z) hxy
  simpa only [scalarBoundaryMap_apply, smul_smul, inv_mul_cancel₀ hρ, one_smul] using h

def scalarBoundaryComplex (K : _root_.Geometry.SimplicialComplex ℝ E) (ρ : ℝ) (hρ : ρ ≠ 0) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  simplicialComplexAffineImage K (scalarBoundaryMap ρ) (scalarBoundaryMap_injective ρ hρ)

theorem scalarBoundaryComplex_mem_faces (K : _root_.Geometry.SimplicialComplex ℝ E)
    (ρ : ℝ) (hρ : ρ ≠ 0) (t : Finset E) :
    t ∈ (scalarBoundaryComplex K ρ hρ).faces ↔
      ∃ s ∈ K.faces, t = s.image (scalarBoundaryMap ρ) :=
  simplicialComplexAffineImage_mem_faces K _ _ t

theorem scalarBoundaryComplex_space (K : _root_.Geometry.SimplicialComplex ℝ E)
    (ρ : ℝ) (hρ : ρ ≠ 0) : (scalarBoundaryComplex K ρ hρ).space = ρ • K.space :=
  simplicialComplexAffineImage_space K _ _

theorem scalarBoundaryComplex_finite_faces (K : _root_.Geometry.SimplicialComplex ℝ E)
    (ρ : ℝ) (hρ : ρ ≠ 0) (hfinite : K.faces.Finite) : (scalarBoundaryComplex K ρ hρ).faces.Finite :=
  simplicialComplexAffineImage_finite_faces K _ _ hfinite

theorem scalarBoundaryComplex_vertices (K : _root_.Geometry.SimplicialComplex ℝ E)
    (ρ : ℝ) (hρ : ρ ≠ 0) : (scalarBoundaryComplex K ρ hρ).vertices = ρ • K.vertices :=
  simplicialComplexAffineImage_vertices K _ _

theorem scalarBoundaryComplex_restrict (K : _root_.Geometry.SimplicialComplex ℝ E)
    (ρ : ℝ) (hρ : ρ ≠ 0) (S : Set E) :
    restrictComplex (scalarBoundaryComplex K ρ hρ) (ρ • S) =
      scalarBoundaryComplex (restrictComplex K S) ρ hρ :=
  simplicialComplexAffineImage_restrict_image K _ _ S

theorem scalarBoundaryComplex_mono {K L : _root_.Geometry.SimplicialComplex ℝ E}
    (hKL : K ≤ L) (ρ : ℝ) (hρ : ρ ≠ 0) :
    scalarBoundaryComplex K ρ hρ ≤ scalarBoundaryComplex L ρ hρ :=
  simplicialComplexAffineImage_mono hKL _ _

theorem scalarBoundaryComplex_space_frontier (K : _root_.Geometry.SimplicialComplex ℝ E)
    (V : Finset E) (hKspace : K.space = frontier (convexHull ℝ (V : Set E)))
    (ρ : ℝ) (hρ : ρ ≠ 0) :
    (scalarBoundaryComplex K ρ hρ).space =
      frontier (convexHull ℝ (scaledPolytopeVertices ρ V : Set E)) := by
  rw [scalarBoundaryComplex_space, hKspace, frontier_scaledPolytopeHull V ρ hρ]

/-- Literal original-face subordination is transported to actual proper
faces of the scaled finite-vertex hull, using the proved scalar face map. -/
theorem scalarBoundaryComplex_faces_subordinate (K : _root_.Geometry.SimplicialComplex ℝ E)
    (V : Finset E)
    (hsub : ∀ s ∈ K.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)),
      (s : Set E) ⊆ G)
    (ρ : ℝ) (hρ : ρ ≠ 0) :
    ∀ t ∈ (scalarBoundaryComplex K ρ hρ).faces,
      ∃ H ∈ properSupportingFaces (convexHull ℝ (scaledPolytopeVertices ρ V : Set E)),
        (t : Set E) ⊆ H := by
  classical
  intro t ht
  obtain ⟨s, hs, rfl⟩ := (scalarBoundaryComplex_mem_faces K ρ hρ t).mp ht
  obtain ⟨G, hG, hsG⟩ := hsub s hs
  refine ⟨ρ • G, ?_, ?_⟩
  · rw [convexHull_scaledPolytopeVertices]
    exact smul_mem_properSupportingFaces hG ρ hρ
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, hsG hx, rfl⟩

end
end RitzMain.Geometry.Collar
