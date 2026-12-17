import RitzMain.Geometry.RelativeConeSimplicialComplex

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Transition
open RitzMain.Geometry RitzMain.Geometry.Collar Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace TaggedCone

structure Pointed (P : Set E) where
  convex : Convex ℝ P
  center : E
  inside : center ∈ intrinsicInterior ℝ P

section Chart

variable (P : Set E) [Nonempty P]

def pointedCenterPoint (hP : Pointed P) : affineSpan ℝ P :=
  ⟨hP.center, subset_affineSpan ℝ P (intrinsicInterior_subset hP.inside)⟩

/-- The actual affine isometry from affine-span points to direction vectors.
Its sign convention is center minus point. -/
def pointedChart (hP : Pointed P) :
    affineSpan ℝ P ≃ᵃⁱ[ℝ] (affineSpan ℝ P).direction :=
  AffineIsometryEquiv.constVSub ℝ (pointedCenterPoint P hP)

theorem pointedChart_center (hP : Pointed P) :
    pointedChart P hP (pointedCenterPoint P hP) = 0 := by
  change pointedCenterPoint P hP -ᵥ pointedCenterPoint P hP = _
  exact vsub_self _

def pointedParam (hP : Pointed P) :
    (affineSpan ℝ P).direction ≃ᵃⁱ[ℝ] affineSpan ℝ P :=
  (pointedChart P hP).symm

theorem pointedChart_param (hP : Pointed P)
    (v : (affineSpan ℝ P).direction) :
    pointedChart P hP (pointedParam P hP v) = v :=
  (pointedChart P hP).apply_symm_apply v

theorem pointedParam_chart (hP : Pointed P) (x : affineSpan ℝ P) :
    pointedParam P hP (pointedChart P hP x) = x :=
  (pointedChart P hP).symm_apply_apply x

theorem pointedParam_zero (hP : Pointed P) :
    pointedParam P hP 0 = pointedCenterPoint P hP := by
  apply (pointedChart P hP).injective
  rw [pointedChart_param, pointedChart_center]

/-- The inverse chart followed by the genuine affine-span inclusion. -/
def pointedInclusion (hP : Pointed P) : (affineSpan ℝ P).direction →ᵃⁱ[ℝ] E :=
  (affineSpan ℝ P).subtypeₐᵢ.comp (pointedParam P hP).toAffineIsometry

theorem pointedInclusion_apply (hP : Pointed P)
    (v : (affineSpan ℝ P).direction) :
    pointedInclusion P hP v = (pointedParam P hP v : E) := rfl

theorem pointedInclusion_injective (hP : Pointed P) :
    Function.Injective (pointedInclusion P hP) :=
  (pointedInclusion P hP).injective

theorem pointedInclusion_range (hP : Pointed P) :
    range (pointedInclusion P hP) = (affineSpan ℝ P : Set E) := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact (pointedParam P hP v).property
  · intro hx
    refine ⟨pointedChart P hP ⟨x, hx⟩, ?_⟩
    rw [pointedInclusion_apply, pointedParam_chart]

theorem pointedInclusion_zero (hP : Pointed P) :
    pointedInclusion P hP 0 = hP.center := by
  rw [pointedInclusion_apply, pointedParam_zero] <;> rfl

/-- The actual body in the direction vector space. -/
def pointedBody (hP : Pointed P) : Set (affineSpan ℝ P).direction :=
  pointedInclusion P hP ⁻¹' P

theorem pointedBody_convex (hP : Pointed P) :
    Convex ℝ (pointedBody P hP) :=
  hP.convex.affine_preimage (pointedInclusion P hP).toAffineMap

theorem pointedInclusion_image_body (hP : Pointed P) :
    pointedInclusion P hP '' pointedBody P hP = P := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hx
    let x' : affineSpan ℝ P := ⟨x, subset_affineSpan ℝ P hx⟩
    have heq : pointedInclusion P hP (pointedChart P hP x') = x := by
      rw [pointedInclusion_apply, pointedParam_chart]
    refine ⟨pointedChart P hP x', ?_, heq⟩
    change pointedInclusion P hP (pointedChart P hP x') ∈ P
    rw [heq]
    exact hx

theorem pointedParam_image_body (hP : Pointed P) :
    pointedParam P hP '' pointedBody P hP =
      ((↑) : affineSpan ℝ P → E) ⁻¹' P := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hx
    refine ⟨pointedChart P hP x, ?_, pointedParam_chart P hP x⟩
    change pointedInclusion P hP (pointedChart P hP x) ∈ P
    rw [pointedInclusion_apply, pointedParam_chart]
    exact hx

theorem pointedBody_isCompact (hP : Pointed P) (hc : IsCompact P) :
    IsCompact (pointedBody P hP) := by
  apply (pointedInclusion P hP).isometry.isEmbedding.isCompact_iff.mpr
  rw [pointedInclusion_image_body]
  exact hc

theorem pointedBody_zero_mem_interior (hP : Pointed P) :
    (0 : (affineSpan ℝ P).direction) ∈ interior (pointedBody P hP) := by
  obtain ⟨x, hx, hxc⟩ := hP.inside
  have hxeq : x = pointedCenterPoint P hP := Subtype.ext hxc
  rw [hxeq] at hx
  change (0 : (affineSpan ℝ P).direction) ∈ interior
    ((pointedParam P hP).toHomeomorph ⁻¹' (((↑) : affineSpan ℝ P → E) ⁻¹' P))
  rw [← (pointedParam P hP).toHomeomorph.preimage_interior]
  change pointedParam P hP 0 ∈ interior (((↑) : affineSpan ℝ P → E) ⁻¹' P)
  rw [pointedParam_zero]
  exact hx

/-- The ordinary chart-body frontier maps to the intrinsic frontier, rather
than the possibly much larger ambient frontier of a lower-dimensional cell. -/
theorem pointedInclusion_image_frontier (hP : Pointed P) :
    pointedInclusion P hP '' frontier (pointedBody P hP) =
      intrinsicFrontier ℝ P := by
  have hfront : pointedParam P hP '' frontier (pointedBody P hP) =
      frontier (((↑) : affineSpan ℝ P → E) ⁻¹' P) := by
    calc
      _ = frontier (pointedParam P hP '' pointedBody P hP) :=
        (pointedParam P hP).toHomeomorph.image_frontier _
      _ = _ := congrArg frontier (pointedParam_image_body P hP)
  calc
    _ = ((↑) : affineSpan ℝ P → E) ''
        (pointedParam P hP '' frontier (pointedBody P hP)) := by
      rw [Set.image_image]
      rfl
    _ = ((↑) : affineSpan ℝ P → E) '' frontier (((↑) : affineSpan ℝ P → E) ⁻¹' P) :=
      congrArg (fun S : Set (affineSpan ℝ P) => ((↑) : affineSpan ℝ P → E) '' S) hfront
    _ = _ := rfl

end Chart

section RelativeCone

variable (P : Set E) [Nonempty P] (hP : Pointed P)

/-- The supplied physical boundary complex in actual affine-span direction
coordinates. Every face is pulled back through the injective chart. -/
def pointedBoundaryComplex (K : _root_.Geometry.SimplicialComplex ℝ E) :
    _root_.Geometry.SimplicialComplex ℝ (affineSpan ℝ P).direction :=
  simplicialComplexAffinePullback K (pointedInclusion P hP).toAffineMap
    (pointedInclusion_injective P hP)

theorem pointedBoundaryComplex_mem_faces
    (K : _root_.Geometry.SimplicialComplex ℝ E)
    (s : Finset (affineSpan ℝ P).direction) :
    s ∈ (pointedBoundaryComplex P hP K).faces ↔
      s.image (pointedInclusion P hP) ∈ K.faces := Iff.rfl

theorem pointedBoundaryComplex_finite_faces
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : K.faces.Finite) :
    (pointedBoundaryComplex P hP K).faces.Finite :=
  simplicialComplexAffinePullback_finite_faces K _
    (pointedInclusion_injective P hP) hfinite

/-- A proper exposed physical face pulls back to an actual nonempty proper
exposed face of the full-dimensional chart body. -/
theorem pointed_preimage_mem_properSupportingFaces {G : Set E}
    (hG : G ∈ properSupportingFaces P) :
    (pointedInclusion P hP) ⁻¹' G ∈
      properSupportingFaces (pointedBody P hP) := by
  let f := (pointedInclusion P hP).toAffineMap
  have himage : f '' pointedBody P hP = P :=
    pointedInclusion_image_body P hP
  have hne : (f ⁻¹' G).Nonempty := by
    obtain ⟨g, hg⟩ := hG.1
    have hgP := hG.2.2.subset hg
    rw [← himage] at hgP
    obtain ⟨x, hx, hfx⟩ := hgP
    exact ⟨x, by change f x ∈ G; rw [hfx]; exact hg⟩
  refine ⟨hne, ?_, isExposed_affine_preimage_of_image_eq f
    (pointedInclusion_injective P hP) himage hG.2.2⟩
  intro heq
  apply hG.2.1
  apply Subset.antisymm hG.2.2.subset
  intro g hgP
  rw [← himage] at hgP
  obtain ⟨x, hxQ, rfl⟩ := hgP
  have hxG : x ∈ f ⁻¹' G := heq.symm ▸ hxQ
  exact hxG

theorem pointedBoundaryComplex_subordinate
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K) :
    boundaryFacesSubordinate (pointedBody P hP) (pointedBoundaryComplex P hP K) := by
  intro s hs
  obtain ⟨G, hG, hsG⟩ := hsub (s.image (pointedInclusion P hP)) hs
  refine ⟨(pointedInclusion P hP) ⁻¹' G,
    pointed_preimage_mem_properSupportingFaces P hP hG, ?_⟩
  intro x hx
  exact hsG (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

theorem pointedInclusion_mem_intrinsicFrontier_iff
    (x : (affineSpan ℝ P).direction) :
    pointedInclusion P hP x ∈ intrinsicFrontier ℝ P ↔
      x ∈ frontier (pointedBody P hP) := by
  rw [← pointedInclusion_image_frontier P hP]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact (pointedInclusion_injective P hP hyx) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem pointedBoundaryComplex_space
    (K : _root_.Geometry.SimplicialComplex ℝ E)
    (hboundary : K.space = intrinsicFrontier ℝ P) :
    (pointedBoundaryComplex P hP K).space = frontier (pointedBody P hP) := by
  have hrange : K.space ⊆ range (pointedInclusion P hP) := by
    rw [hboundary, ← pointedInclusion_image_frontier P hP]
    exact image_subset_range _ _
  rw [pointedBoundaryComplex, simplicialComplexAffinePullback_space K _
    (pointedInclusion_injective P hP) hrange]
  ext x
  change pointedInclusion P hP x ∈ K.space ↔ _
  rw [hboundary]
  exact pointedInclusion_mem_intrinsicFrontier_iff P hP x

/-- The actual relative cone, transported back into the original ambient
space. Compactness and boundary coverage are needed only for its coverage
theorem, not for its construction. -/
def pointedConeComplex (K : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate P K) : _root_.Geometry.SimplicialComplex ℝ E :=
  simplicialComplexAffineImage
    (coneComplex (pointedBody_convex P hP)
      (pointedBody_zero_mem_interior P hP) (pointedBoundaryComplex P hP K)
      (pointedBoundaryComplex_subordinate P hP K hsub))
    (pointedInclusion P hP).toAffineMap
    (pointedInclusion_injective P hP)

theorem pointedConeComplex_finite_faces
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hfinite : K.faces.Finite) : (pointedConeComplex P hP K hsub).faces.Finite :=
  simplicialComplexAffineImage_finite_faces _ _ _
    (coneComplex_finite_faces _ _ _ _ (pointedBoundaryComplex_finite_faces P hP K hfinite))

theorem pointedConeComplex_contains_base
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    {s : Finset E} (hs : s ∈ K.faces) : s ∈ (pointedConeComplex P hP K hsub).faces := by
  have hsP : (s : Set E) ⊆ P :=
    (_root_.Geometry.SimplicialComplex.subset_space hs).trans
      (boundaryFacesSubordinate_space_subset hP.convex hsub)
  have hsrange : (s : Set E) ⊆ range (pointedInclusion P hP).toAffineMap := by
    change (s : Set E) ⊆ range (pointedInclusion P hP)
    rw [pointedInclusion_range]
    exact hsP.trans (subset_affineSpan ℝ P)
  obtain ⟨t, hts⟩ := finite_vertices_lift (pointedInclusion P hP).toAffineMap
    (pointedInclusion_injective P hP) s hsrange
  have ht : t ∈ (pointedBoundaryComplex P hP K).faces := by
    change t.image (pointedInclusion P hP).toAffineMap ∈ K.faces
    rw [hts]
    exact hs
  have himage := simplicialComplexAffineImage_image_face
    (coneComplex (pointedBody_convex P hP)
      (pointedBody_zero_mem_interior P hP) (pointedBoundaryComplex P hP K)
      (pointedBoundaryComplex_subordinate P hP K hsub))
    (pointedInclusion P hP).toAffineMap (pointedInclusion_injective P hP)
    (coneComplex_contains_base _ _ _ _ ht)
  rw [hts] at himage
  exact himage

theorem pointedConeComplex_space
    (hcompact : IsCompact P) (K : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate P K) (hboundary : K.space = intrinsicFrontier ℝ P) :
    (pointedConeComplex P hP K hsub).space = P := by
  rw [pointedConeComplex, simplicialComplexAffineImage_space,
    coneComplex_space_eq_body (pointedBody_convex P hP)
      (pointedBody_isCompact P hP hcompact)
      (pointedBody_zero_mem_interior P hP) (pointedBoundaryComplex P hP K)
      (pointedBoundaryComplex_subordinate P hP K hsub)
      (pointedBoundaryComplex_space P hP K hboundary)]
  exact pointedInclusion_image_body P hP

/-- Literal intrinsic-boundary preservation, including the zero-dimensional
case where the boundary complex is empty. -/
theorem pointedConeComplex_boundary_faces_iff
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hboundary : K.space = intrinsicFrontier ℝ P) (s : Finset E) :
    (s ∈ (pointedConeComplex P hP K hsub).faces ∧ (s : Set E) ⊆ intrinsicFrontier ℝ P) ↔
      s ∈ K.faces := by
  constructor
  · rintro ⟨hs, hsboundary⟩
    obtain ⟨t, ht, rfl⟩ := (simplicialComplexAffineImage_mem_faces _ _ _ s).mp hs
    have htboundary : (t : Set (affineSpan ℝ P).direction) ⊆
        frontier (pointedBody P hP) := by
      intro x hx
      exact (pointedInclusion_mem_intrinsicFrontier_iff P hP x).mp
        (hsboundary (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    exact (coneComplex_boundary_faces_iff _ _ _ _ t).mp ⟨ht, htboundary⟩
  · intro hs
    refine ⟨pointedConeComplex_contains_base P hP K hsub hs, ?_⟩
    rw [← hboundary]
    exact _root_.Geometry.SimplicialComplex.subset_space hs

/-- Restricting the filled complex to any prescribed boundary subset retains
exactly the original boundary faces on that subset. -/
theorem pointedConeComplex_restrict_subset_boundary
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hboundary : K.space = intrinsicFrontier ℝ P) {S : Set E}
    (hS : S ⊆ intrinsicFrontier ℝ P) :
    restrictComplex (pointedConeComplex P hP K hsub) S = restrictComplex K S := by
  ext s
  change (s ∈ (pointedConeComplex P hP K hsub).faces ∧ (s : Set E) ⊆ S) ↔
    s ∈ K.faces ∧ (s : Set E) ⊆ S
  constructor
  · rintro ⟨hs, hsS⟩
    exact ⟨(pointedConeComplex_boundary_faces_iff P hP K hsub hboundary s).mp
      ⟨hs, hsS.trans hS⟩, hsS⟩
  · rintro ⟨hs, hsS⟩
    exact ⟨pointedConeComplex_contains_base P hP K hsub hs, hsS⟩

/-- Every vertex is either the chosen center or the image of a
vertex of a genuine base face. The latter is covered by the given
tag on the original boundary, without any extension to convex hulls. -/
theorem pointedConeComplex_tag
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (tag : E → Prop) (hc : tag hP.center)
    (ht : ∀ s ∈ K.faces, ∀ x ∈ s, tag x) :
    ∀ s ∈ (pointedConeComplex P hP K hsub).faces, ∀ x ∈ s, tag x := by
  intro s hs
  obtain ⟨t,ht',rfl⟩ := (simplicialComplexAffineImage_mem_faces _ _ _ s).mp hs
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  change tag (pointedInclusion P hP z)
  by_cases hzero : z = 0
  · rw [hzero,pointedInclusion_zero]
    exact hc
  obtain ⟨_,q,hq⟩ := (coneComplex_mem_faces (pointedBody_convex P hP)
    (pointedBody_zero_mem_interior P hP) (pointedBoundaryComplex P hP K)
    (pointedBoundaryComplex_subordinate P hP K hsub) t).mp ht'
  cases q with
  | none =>
    exact (hzero (Finset.mem_singleton.mp (hq hz))).elim
  | some u =>
    letI : DecidableEq (affineSpan ℝ P).direction := fun a b => Classical.propDecidable (a = b)
    have hzu : z ∈ u.val := (Finset.mem_insert.mp (hq hz)).resolve_left hzero
    have hbase := (pointedBoundaryComplex_mem_faces P hP K u.val).mp u.property
    exact ht _ hbase (pointedInclusion P hP z) (Finset.mem_image.mpr ⟨z,hzu,rfl⟩)

end RelativeCone

end TaggedCone

open TaggedCone

theorem cone_tagged (P : Set E) (hP : Convex ℝ P)
    (hne : P.Nonempty) (hcompact : IsCompact P)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hboundary : K.space = intrinsicFrontier ℝ P) (hfinite : K.faces.Finite)
    (tag : E → Prop) (hc : ∃ x ∈ intrinsicInterior ℝ P, tag x)
    (ht : ∀ s ∈ K.faces, ∀ x ∈ s, tag x) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space = P ∧ L.faces.Finite ∧
      (∀ s ∈ K.faces, s ∈ L.faces) ∧
      (∀ s : Finset E, (s ∈ L.faces ∧ (s : Set E) ⊆ intrinsicFrontier ℝ P) ↔ s ∈ K.faces) ∧
      (∀ S : Set E, S ⊆ intrinsicFrontier ℝ P → restrictComplex L S = restrictComplex K S) ∧
      (∀ s ∈ L.faces, ∀ x ∈ s, tag x) := by
  letI : Nonempty P := hne.to_subtype
  obtain ⟨x,hx,hxt⟩ := hc
  let B : TaggedCone.Pointed P := ⟨hP,x,hx⟩
  exact ⟨pointedConeComplex P B K hsub,
    pointedConeComplex_space P B hcompact K hsub hboundary,
    pointedConeComplex_finite_faces P B K hsub hfinite,
    fun _ hs => pointedConeComplex_contains_base P B K hsub hs,
    pointedConeComplex_boundary_faces_iff P B K hsub hboundary,
    fun _ hS => pointedConeComplex_restrict_subset_boundary P B K hsub hboundary hS,
    pointedConeComplex_tag P B K hsub tag hxt ht⟩

end RitzPk.Completion.Geometry.Transition
