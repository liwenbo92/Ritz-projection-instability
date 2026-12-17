import RitzMain.Geometry.FinitePolytopeFaces
import RitzMain.Geometry.RelativePolytopeGeometry
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
Supporting faces in the actual affine span of a polytope.

Proper exposed faces exclude intrinsic interior points even when the original
body has empty ambient interior. Relative boundary coverage will use genuine
separation in the affine-span direction space, without a boundary-cover input.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A proper exposing functional remains nonconstant on the affine span of
the body. Its open-map property there excludes intrinsic interior maximizers. -/
theorem proper_exposed_not_mem_intrinsicInterior {P G : Set E}
    (hG : IsExposed ℝ P G) (hproper : G ≠ P) {x : E} (hx : x ∈ G) :
    x ∉ intrinsicInterior ℝ P := by
  obtain ⟨f, hfG, hf⟩ := exposing_functional_level_at hG hx
  have hxP : x ∈ P := hG.subset hx
  let x' : affineSpan ℝ P := ⟨x, mem_affineSpan ℝ hxP⟩
  letI : Nonempty (affineSpan ℝ P) := ⟨x'⟩
  let F : affineSpan ℝ P →ᵃ[ℝ] ℝ :=
    f.toLinearMap.toAffineMap.comp (affineSpan ℝ P).subtype
  have hF : F.linear ≠ 0 := by
    intro hzero
    obtain ⟨a, ha⟩ := F.linear_eq_zero_iff_exists_const.mp hzero
    apply hproper
    apply Subset.antisymm hG.subset
    intro y hy
    rw [hfG]
    refine ⟨hy, ?_⟩
    change F ⟨y, mem_affineSpan ℝ hy⟩ = F x'
    rw [ha]
    rfl
  have hFopen : IsOpenMap F := AffineMap.isOpenMap_linear_iff.mp
    (F.linear.isOpenMap_of_finiteDimensional (LinearMap.surjective_iff_ne_zero.mpr hF))
  intro hxi
  obtain ⟨y, hy, hyx⟩ := hxi
  have hsub : F '' interior ((↑) ⁻¹' P : Set (affineSpan ℝ P)) ⊆ Iic (f x) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzP : z ∈ ((↑) ⁻¹' P : Set (affineSpan ℝ P)) := interior_subset hz
    exact hf z hzP
  have hlt : f x ∈ interior (Iic (f x)) :=
    (interior_maximal hsub (hFopen _ isOpen_interior))
      ⟨y, hy, by change f (y : E) = f x; rw [hyx]⟩
  exact (lt_irrefl (f x)) (by simpa only [interior_Iic, mem_Iio] using hlt)

theorem proper_exposed_subset_intrinsicFrontier {P G : Set E}
    (hG : IsExposed ℝ P G) (hproper : G ≠ P) : G ⊆ intrinsicFrontier ℝ P := by
  intro x hx
  have hxP : x ∈ P := hG.subset hx
  refine ⟨⟨x, mem_affineSpan ℝ hxP⟩, ⟨subset_closure hxP, ?_⟩, rfl⟩
  intro hxi
  exact proper_exposed_not_mem_intrinsicInterior hG hproper hx
    ⟨⟨x, mem_affineSpan ℝ hxP⟩, hxi, rfl⟩

/-- Inside the body, membership in the affine span of a nonempty exposed
face forces membership in the face itself. -/
theorem affineSpan_exposed_face_inter_subset {P G : Set E}
    (hG : IsExposed ℝ P G) (hne : G.Nonempty) :
    (affineSpan ℝ G : Set E) ∩ P ⊆ G := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨f, hfG, _hf⟩ := exposing_functional_level_at hG hz
  have hagree : G.EqOn f.toLinearMap.toAffineMap (AffineMap.const ℝ E (f z)) := by
    intro x hx
    change f x = f z
    rw [hfG] at hx
    exact hx.2
  rintro x ⟨hxspan, hxP⟩
  rw [hfG]
  exact ⟨hxP, AffineMap.eqOn_affineSpan hagree hxspan⟩

/-- The eventual coning apex lies outside every nonempty proper exposed
face's affine span. This statement uses intrinsic, not ambient, interior. -/
theorem intrinsicInterior_not_mem_affineSpan_proper_exposed {P G : Set E}
    (hG : IsExposed ℝ P G) (hne : G.Nonempty) (hproper : G ≠ P)
    {c : E} (hc : c ∈ intrinsicInterior ℝ P) : c ∉ affineSpan ℝ G := by
  intro hcspan
  have hcG : c ∈ G := affineSpan_exposed_face_inter_subset hG hne
    ⟨hcspan, intrinsicInterior_subset hc⟩
  exact proper_exposed_not_mem_intrinsicInterior hG hproper hcG hc

/-- An exposing functional in an injective affine chart extends to the
finite-dimensional ambient space. The additive affine constant cancels in
the maximizer comparison, so no sign convention for the chart is imposed. -/
theorem isExposed_image_affine_embedding [FiniteDimensional ℝ E]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (i : D →ᵃ[ℝ] E) (hi : Function.Injective i) {K G : Set D}
    (hG : IsExposed ℝ K G) : IsExposed ℝ (i '' K) (i '' G) := by
  rintro ⟨_x, v, hvG, rfl⟩
  obtain ⟨l, hl⟩ := hG ⟨v, hvG⟩
  have hlin : LinearMap.ker i.linear = ⊥ :=
    LinearMap.ker_eq_bot.mpr (i.linear_injective_iff.mpr hi)
  obtain ⟨r, hr⟩ := i.linear.exists_leftInverse_of_injective hlin
  let L : E →L[ℝ] ℝ := (l.toLinearMap.comp r).toContinuousLinearMap
  have hlinear (w : D) : L (i.linear w) = l w := by
    have hw := congrArg (fun f : D →ₗ[ℝ] D => f w) hr
    change r (i.linear w) = w at hw
    change l (r (i.linear w)) = l w
    rw [hw]
  have hformula (w : D) : L (i w) = l w + L (i 0) := by
    have hiw : i w = i.linear w + i 0 := congrFun i.decomp w
    rw [hiw, map_add, hlinear]
  refine ⟨L, ?_⟩
  ext x
  constructor
  · rintro ⟨w, hwG, rfl⟩
    have hw : w ∈ K ∧ ∀ z ∈ K, l z ≤ l w := by
      simpa only [hl, mem_setOf_eq] using hwG
    refine ⟨⟨w, hw.1, rfl⟩, ?_⟩
    rintro _ ⟨z, hzK, rfl⟩
    rw [hformula z, hformula w]
    exact add_le_add (hw.2 z hzK) le_rfl
  · rintro ⟨⟨w, hwK, rfl⟩, hwmax⟩
    refine ⟨w, ?_, rfl⟩
    rw [hl]
    refine ⟨hwK, fun z hzK => ?_⟩
    have hle := hwmax (i z) ⟨z, hzK, rfl⟩
    rw [hformula z, hformula w] at hle
    exact (add_le_add_iff_right _).mp hle

theorem image_mem_properSupportingFaces [FiniteDimensional ℝ E]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (i : D →ᵃ[ℝ] E) (hi : Function.Injective i) {K G : Set D}
    (hG : G ∈ properSupportingFaces K) : i '' G ∈ properSupportingFaces (i '' K) := by
  refine ⟨hG.1.image i, ?_, isExposed_image_affine_embedding i hi hG.2.2⟩
  intro heq
  apply hG.2.1
  apply Subset.antisymm hG.2.2.subset
  intro z hzK
  have hiz : i z ∈ i '' G := by rw [heq]; exact ⟨z, hzK, rfl⟩
  obtain ⟨w, hwG, hwz⟩ := hiz
  exact hi hwz ▸ hwG

/-- Separation is carried out in the direction of the actual affine span.
The resulting chart face is then exposed by an extended ambient functional.
Thus no nonempty ambient interior or desired boundary-cover input is used. -/
theorem exists_proper_supporting_face_of_mem_intrinsicFrontier [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex ℝ P) (hclosed : IsClosed P) {x : E}
    (hx : x ∈ intrinsicFrontier ℝ P) : ∃ G ∈ properSupportingFaces P, x ∈ G := by
  have hne : P.Nonempty := ⟨x, intrinsicFrontier_subset hclosed hx⟩
  letI : Nonempty P := hne.to_subtype
  let i := relativePolytopeInclusion P hP
  let K := relativePolytopeBody P hP
  have hKclosed : IsClosed K := hclosed.preimage i.continuous
  have hximage : x ∈ i '' frontier K := by
    change x ∈ relativePolytopeInclusion P hP '' frontier (relativePolytopeBody P hP)
    rw [relativePolytopeInclusion_image_frontier]
    exact hx
  obtain ⟨z, hzfront, rfl⟩ := hximage
  obtain ⟨G, hG, hzG⟩ := exists_proper_supporting_face_of_mem_frontier
    (relativePolytopeBody_convex P hP) hKclosed
    (relativePolytopeBody_zero_mem_interior P hP) hzfront
  refine ⟨i '' G, ?_, z, hzG, rfl⟩
  have hface := image_mem_properSupportingFaces i.toAffineMap i.injective hG
  change i '' G ∈ properSupportingFaces (i '' K) at hface
  have himage : i '' K = P := relativePolytopeInclusion_image_body P hP
  rwa [himage] at hface

theorem sUnion_properSupportingFaces_eq_intrinsicFrontier [FiniteDimensional ℝ E]
    {P : Set E} (hP : Convex ℝ P) (hclosed : IsClosed P) :
    ⋃₀ properSupportingFaces P = intrinsicFrontier ℝ P := by
  apply Subset.antisymm
  · rintro x ⟨G, hG, hxG⟩
    exact proper_exposed_subset_intrinsicFrontier hG.2.2 hG.2.1 hxG
  · intro x hx
    exact mem_sUnion.mpr
      (exists_proper_supporting_face_of_mem_intrinsicFrontier hP hclosed hx)

/-- In particular, the relative boundary of every finite vertex hull is the
union of its actual nonempty proper exposed faces, including degenerate hulls. -/
theorem intrinsicFrontier_convexHull_eq_sUnion_properSupportingFaces [FiniteDimensional ℝ E]
    (V : Finset E) : intrinsicFrontier ℝ (convexHull ℝ (V : Set E)) =
      ⋃₀ properSupportingFaces (convexHull ℝ (V : Set E)) := by
  exact (sUnion_properSupportingFaces_eq_intrinsicFrontier (convex_convexHull ℝ _)
    (V.finite_toSet.isCompact_convexHull ℝ).isClosed).symm

end RitzMain.Geometry.Collar
