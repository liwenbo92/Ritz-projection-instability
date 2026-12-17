import RitzMain.Geometry.ConeSimplicialComplex
import RitzMain.Geometry.RelativePolytopeGeometry
import RitzMain.Geometry.SimplicialComplexAffinePullback
import RitzMain.Geometry.ExposedComplexGluing

/-!
Compatible coning in the actual affine span of a nonempty compact convex cell.
The supplied boundary complex and its proper-face subordination are pulled
through the certified intrinsic chart. Exposure, cone independence, cone
intersections, coverage and literal preservation of the boundary are derived.
No ambient full-dimensionality or cone-compatibility conclusion is an input.
-/

set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Surjectivity onto the body and injectivity of the affine chart transport
an actual exposing functional to its preimage. The affine constant cancels. -/
theorem isExposed_affine_preimage_of_image_eq
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (f : D →ᵃ[ℝ] E) (hf : Function.Injective f) {Q : Set D} {P G : Set E}
    (himage : f '' Q = P) (hG : IsExposed ℝ P G) :
    IsExposed ℝ Q (f ⁻¹' G) := by
  rintro ⟨x, hx⟩
  obtain ⟨l, hl⟩ := hG ⟨f x, hx⟩
  let L : D →L[ℝ] ℝ := (l.toLinearMap.comp f.linear).toContinuousLinearMap
  have hformula (w : D) : l (f w) = L w + l (f 0) := by
    have hfw : f w = f.linear w + f 0 := congrFun f.decomp w
    rw [hfw, map_add]
    rfl
  refine ⟨L, ?_⟩
  ext z
  change f z ∈ G ↔ z ∈ Q ∧ ∀ w ∈ Q, L w ≤ L z
  rw [hl]
  constructor
  · rintro ⟨hzP, hzmax⟩
    have hzQ : z ∈ Q := by
      rw [← himage] at hzP
      obtain ⟨w, hwQ, hwz⟩ := hzP
      exact hf hwz ▸ hwQ
    refine ⟨hzQ, fun w hwQ => ?_⟩
    have hwP : f w ∈ P := himage ▸ mem_image_of_mem f hwQ
    have hle := hzmax (f w) hwP
    rw [hformula w, hformula z] at hle
    exact (add_le_add_iff_right _).mp hle
  · rintro ⟨hzQ, hzmax⟩
    refine ⟨himage ▸ mem_image_of_mem f hzQ, ?_⟩
    intro y hyP
    rw [← himage] at hyP
    obtain ⟨w, hwQ, rfl⟩ := hyP
    rw [hformula w, hformula z]
    exact add_le_add (hzmax w hwQ) le_rfl

/-- The given boundary subordination already places its entire complex in
the original convex body. -/
theorem boundaryFacesSubordinate_space_subset {P : Set E} (hP : Convex ℝ P)
    {K : _root_.Geometry.SimplicialComplex ℝ E} (hsub : boundaryFacesSubordinate P K) :
    K.space ⊆ P := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨G, hG, hsG⟩ := hsub s hs
  exact (convexHull_min hsG (hG.2.2.convex hP) hxs) |> hG.2.2.subset

variable [FiniteDimensional ℝ E]

section RelativeCone

variable (P : Set E) [Nonempty P] (hP : Convex ℝ P)

/-- The supplied physical boundary complex in actual affine-span direction
coordinates. Every face is pulled back through the injective chart. -/
def relativeBoundaryComplex (K : _root_.Geometry.SimplicialComplex ℝ E) :
    _root_.Geometry.SimplicialComplex ℝ (affineSpan ℝ P).direction :=
  simplicialComplexAffinePullback K (relativePolytopeInclusion P hP).toAffineMap
    (relativePolytopeInclusion_injective P hP)

theorem relativeBoundaryComplex_mem_faces
    (K : _root_.Geometry.SimplicialComplex ℝ E)
    (s : Finset (affineSpan ℝ P).direction) :
    s ∈ (relativeBoundaryComplex P hP K).faces ↔
      s.image (relativePolytopeInclusion P hP) ∈ K.faces := Iff.rfl

theorem relativeBoundaryComplex_finite_faces
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : K.faces.Finite) :
    (relativeBoundaryComplex P hP K).faces.Finite :=
  simplicialComplexAffinePullback_finite_faces K _
    (relativePolytopeInclusion_injective P hP) hfinite

/-- A proper exposed physical face pulls back to an actual nonempty proper
exposed face of the full-dimensional chart body. -/
theorem relativePolytope_preimage_mem_properSupportingFaces {G : Set E}
    (hG : G ∈ properSupportingFaces P) :
    (relativePolytopeInclusion P hP) ⁻¹' G ∈
      properSupportingFaces (relativePolytopeBody P hP) := by
  let f := (relativePolytopeInclusion P hP).toAffineMap
  have himage : f '' relativePolytopeBody P hP = P :=
    relativePolytopeInclusion_image_body P hP
  have hne : (f ⁻¹' G).Nonempty := by
    obtain ⟨g, hg⟩ := hG.1
    have hgP := hG.2.2.subset hg
    rw [← himage] at hgP
    obtain ⟨x, hx, hfx⟩ := hgP
    exact ⟨x, by change f x ∈ G; rw [hfx]; exact hg⟩
  refine ⟨hne, ?_, isExposed_affine_preimage_of_image_eq f
    (relativePolytopeInclusion_injective P hP) himage hG.2.2⟩
  intro heq
  apply hG.2.1
  apply Subset.antisymm hG.2.2.subset
  intro g hgP
  rw [← himage] at hgP
  obtain ⟨x, hxQ, rfl⟩ := hgP
  have hxG : x ∈ f ⁻¹' G := heq.symm ▸ hxQ
  exact hxG

theorem relativeBoundaryComplex_subordinate
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K) :
    boundaryFacesSubordinate (relativePolytopeBody P hP) (relativeBoundaryComplex P hP K) := by
  intro s hs
  obtain ⟨G, hG, hsG⟩ := hsub (s.image (relativePolytopeInclusion P hP)) hs
  refine ⟨(relativePolytopeInclusion P hP) ⁻¹' G,
    relativePolytope_preimage_mem_properSupportingFaces P hP hG, ?_⟩
  intro x hx
  exact hsG (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

theorem relativePolytopeInclusion_mem_intrinsicFrontier_iff
    (x : (affineSpan ℝ P).direction) :
    relativePolytopeInclusion P hP x ∈ intrinsicFrontier ℝ P ↔
      x ∈ frontier (relativePolytopeBody P hP) := by
  rw [← relativePolytopeInclusion_image_frontier P hP]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact (relativePolytopeInclusion_injective P hP hyx) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem relativeBoundaryComplex_space
    (K : _root_.Geometry.SimplicialComplex ℝ E)
    (hboundary : K.space = intrinsicFrontier ℝ P) :
    (relativeBoundaryComplex P hP K).space = frontier (relativePolytopeBody P hP) := by
  have hrange : K.space ⊆ range (relativePolytopeInclusion P hP) := by
    rw [hboundary, ← relativePolytopeInclusion_image_frontier P hP]
    exact image_subset_range _ _
  rw [relativeBoundaryComplex, simplicialComplexAffinePullback_space K _
    (relativePolytopeInclusion_injective P hP) hrange]
  ext x
  change relativePolytopeInclusion P hP x ∈ K.space ↔ _
  rw [hboundary]
  exact relativePolytopeInclusion_mem_intrinsicFrontier_iff P hP x

/-- The actual relative cone, transported back into the original ambient
space. Compactness and boundary coverage are needed only for its coverage
theorem, not for its construction. -/
def relativeConeComplex (K : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate P K) : _root_.Geometry.SimplicialComplex ℝ E :=
  simplicialComplexAffineImage
    (coneComplex (relativePolytopeBody_convex P hP)
      (relativePolytopeBody_zero_mem_interior P hP) (relativeBoundaryComplex P hP K)
      (relativeBoundaryComplex_subordinate P hP K hsub))
    (relativePolytopeInclusion P hP).toAffineMap
    (relativePolytopeInclusion_injective P hP)

theorem relativeConeComplex_finite_faces
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hfinite : K.faces.Finite) : (relativeConeComplex P hP K hsub).faces.Finite :=
  simplicialComplexAffineImage_finite_faces _ _ _
    (coneComplex_finite_faces _ _ _ _ (relativeBoundaryComplex_finite_faces P hP K hfinite))

theorem relativeConeComplex_contains_base
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    {s : Finset E} (hs : s ∈ K.faces) : s ∈ (relativeConeComplex P hP K hsub).faces := by
  have hsP : (s : Set E) ⊆ P :=
    (_root_.Geometry.SimplicialComplex.subset_space hs).trans
      (boundaryFacesSubordinate_space_subset hP hsub)
  have hsrange : (s : Set E) ⊆ range (relativePolytopeInclusion P hP).toAffineMap := by
    change (s : Set E) ⊆ range (relativePolytopeInclusion P hP)
    rw [relativePolytopeInclusion_range]
    exact hsP.trans (subset_affineSpan ℝ P)
  obtain ⟨t, hts⟩ := finite_vertices_lift (relativePolytopeInclusion P hP).toAffineMap
    (relativePolytopeInclusion_injective P hP) s hsrange
  have ht : t ∈ (relativeBoundaryComplex P hP K).faces := by
    change t.image (relativePolytopeInclusion P hP).toAffineMap ∈ K.faces
    rw [hts]
    exact hs
  have himage := simplicialComplexAffineImage_image_face
    (coneComplex (relativePolytopeBody_convex P hP)
      (relativePolytopeBody_zero_mem_interior P hP) (relativeBoundaryComplex P hP K)
      (relativeBoundaryComplex_subordinate P hP K hsub))
    (relativePolytopeInclusion P hP).toAffineMap (relativePolytopeInclusion_injective P hP)
    (coneComplex_contains_base _ _ _ _ ht)
  rw [hts] at himage
  exact himage

theorem relativeConeComplex_space
    (hcompact : IsCompact P) (K : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate P K) (hboundary : K.space = intrinsicFrontier ℝ P) :
    (relativeConeComplex P hP K hsub).space = P := by
  rw [relativeConeComplex, simplicialComplexAffineImage_space,
    coneComplex_space_eq_body (relativePolytopeBody_convex P hP)
      (relativePolytopeBody_isCompact P hP hcompact)
      (relativePolytopeBody_zero_mem_interior P hP) (relativeBoundaryComplex P hP K)
      (relativeBoundaryComplex_subordinate P hP K hsub)
      (relativeBoundaryComplex_space P hP K hboundary)]
  exact relativePolytopeInclusion_image_body P hP

/-- Literal intrinsic-boundary preservation, including the zero-dimensional
case where the boundary complex is empty. -/
theorem relativeConeComplex_boundary_faces_iff
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hboundary : K.space = intrinsicFrontier ℝ P) (s : Finset E) :
    (s ∈ (relativeConeComplex P hP K hsub).faces ∧ (s : Set E) ⊆ intrinsicFrontier ℝ P) ↔
      s ∈ K.faces := by
  constructor
  · rintro ⟨hs, hsboundary⟩
    obtain ⟨t, ht, rfl⟩ := (simplicialComplexAffineImage_mem_faces _ _ _ s).mp hs
    have htboundary : (t : Set (affineSpan ℝ P).direction) ⊆
        frontier (relativePolytopeBody P hP) := by
      intro x hx
      exact (relativePolytopeInclusion_mem_intrinsicFrontier_iff P hP x).mp
        (hsboundary (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    exact (coneComplex_boundary_faces_iff _ _ _ _ t).mp ⟨ht, htboundary⟩
  · intro hs
    refine ⟨relativeConeComplex_contains_base P hP K hsub hs, ?_⟩
    rw [← hboundary]
    exact _root_.Geometry.SimplicialComplex.subset_space hs

theorem relativeConeComplex_restrict_boundary
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hboundary : K.space = intrinsicFrontier ℝ P) :
    restrictComplex (relativeConeComplex P hP K hsub) (intrinsicFrontier ℝ P) = K := by
  ext s
  exact relativeConeComplex_boundary_faces_iff P hP K hsub hboundary s

/-- Restricting the filled complex to any prescribed boundary subset retains
exactly the original boundary faces on that subset. -/
theorem relativeConeComplex_restrict_subset_boundary
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hboundary : K.space = intrinsicFrontier ℝ P) {S : Set E}
    (hS : S ⊆ intrinsicFrontier ℝ P) :
    restrictComplex (relativeConeComplex P hP K hsub) S = restrictComplex K S := by
  ext s
  change (s ∈ (relativeConeComplex P hP K hsub).faces ∧ (s : Set E) ⊆ S) ↔
    s ∈ K.faces ∧ (s : Set E) ⊆ S
  constructor
  · rintro ⟨hs, hsS⟩
    exact ⟨(relativeConeComplex_boundary_faces_iff P hP K hsub hboundary s).mp
      ⟨hs, hsS.trans hS⟩, hsS⟩
  · rintro ⟨hs, hsS⟩
    exact ⟨relativeConeComplex_contains_base P hP K hsub hs, hsS⟩

end RelativeCone

/-- A finite prescribed triangulation of the actual relative boundary extends
to a finite complex on the cell, preserving every boundary restriction. -/
theorem exists_relative_cone_complex (P : Set E) (hP : Convex ℝ P)
    (hne : P.Nonempty) (hcompact : IsCompact P)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hboundary : K.space = intrinsicFrontier ℝ P) (hfinite : K.faces.Finite) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space = P ∧ L.faces.Finite ∧
      (∀ s ∈ K.faces, s ∈ L.faces) ∧
      (∀ s : Finset E, (s ∈ L.faces ∧ (s : Set E) ⊆ intrinsicFrontier ℝ P) ↔ s ∈ K.faces) ∧
      (∀ S : Set E, S ⊆ intrinsicFrontier ℝ P → restrictComplex L S = restrictComplex K S) := by
  letI : Nonempty P := hne.to_subtype
  refine ⟨relativeConeComplex P hP K hsub,
    relativeConeComplex_space P hP hcompact K hsub hboundary,
    relativeConeComplex_finite_faces P hP K hsub hfinite,
    fun _ hs => relativeConeComplex_contains_base P hP K hsub hs,
    relativeConeComplex_boundary_faces_iff P hP K hsub hboundary, ?_⟩
  exact fun _ hS => relativeConeComplex_restrict_subset_boundary P hP K hsub hboundary hS

end
end RitzMain.Geometry.Collar
