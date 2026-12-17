import RitzMain.Geometry.RelativeConeSimplicialComplex

/-!
The checked relative cone construction can use any given actual relative
interior apex. Here the affine-span direction chart is centered at that
point, retaining the literal original boundary complex and its faces.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem exists_intrinsic_chart_at (P : Set E) (hP : Convex ℝ P) (hC : IsCompact P)
    (c : E) (hc : c ∈ intrinsicInterior ℝ P) :
    ∃ j : (affineSpan ℝ P).direction →ᵃⁱ[ℝ] E,
      range j = (affineSpan ℝ P : Set E) ∧ j 0 = c ∧ j '' (j ⁻¹' P) = P ∧
      Convex ℝ (j ⁻¹' P) ∧ IsCompact (j ⁻¹' P) ∧ (0 : (affineSpan ℝ P).direction) ∈ interior (j ⁻¹' P) ∧
      j '' frontier (j ⁻¹' P) = intrinsicFrontier ℝ P := by
  let A := affineSpan ℝ P
  obtain ⟨z, hz, hzc⟩ := mem_intrinsicInterior.mp hc
  letI : Nonempty A := ⟨z⟩
  let e := AffineIsometryEquiv.vaddConst ℝ z
  let j := A.subtypeₐᵢ.comp e.toAffineIsometry
  have hzero : e (0 : A.direction) = z := by
    change (0 : A.direction) +ᵥ z = z
    exact zero_vadd _ _
  have hr : range j = (A : Set E) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact (e u).property
    · intro hx
      obtain ⟨u, hu⟩ := e.surjective (⟨x, hx⟩ : A)
      exact ⟨u, congrArg Subtype.val hu⟩
  have himage : j '' (j ⁻¹' P) = P := image_preimage_eq_of_subset (by rw [hr]; exact subset_affineSpan ℝ P)
  have hcomp : IsCompact (j ⁻¹' P) := j.isometry.isEmbedding.isCompact_iff.mpr (himage.symm ▸ hC)
  have h0 : (0 : A.direction) ∈ interior (j ⁻¹' P) := by
    change (0 : A.direction) ∈ interior (e.toHomeomorph ⁻¹' (((↑) : A → E) ⁻¹' P))
    rw [← e.toHomeomorph.preimage_interior]
    change e 0 ∈ interior (((↑) : A → E) ⁻¹' P)
    rwa [hzero]
  have hfront : j '' frontier (j ⁻¹' P) = intrinsicFrontier ℝ P := by
    let S : Set A := ((↑) : A → E) ⁻¹' P
    have hefront : e '' frontier (e.toHomeomorph ⁻¹' S) = frontier S := by
      calc
        _ = frontier (e.toHomeomorph '' (e.toHomeomorph ⁻¹' S)) := e.toHomeomorph.image_frontier _
        _ = _ := by rw [e.toHomeomorph.image_preimage]
    calc
      _ = ((↑) : A → E) '' (e '' frontier (e.toHomeomorph ⁻¹' S)) := by
        rw [Set.image_image]
        rfl
      _ = ((↑) : A → E) '' frontier S := congrArg (fun T : Set A => ((↑) : A → E) '' T) hefront
      _ = _ := rfl
  refine ⟨j, hr, ?_, himage, hP.affine_preimage j.toAffineMap, hcomp, h0, hfront⟩
  change (e 0 : E) = c
  rwa [hzero]

/-- An exact boundary cone at an actual chosen apex, with every new face
subordinate to the cone on one original boundary simplex. -/
theorem exists_relative_cone_at
    (P : Set E) (hP : Convex ℝ P) (hC : IsCompact P) (c : E) (hc : c ∈ intrinsicInterior ℝ P)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hSub : boundaryFacesSubordinate P K)
    (hBd : K.space = intrinsicFrontier ℝ P) (hK : K.faces.Finite) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E, L.space = P ∧ L.faces.Finite ∧
      restrictComplex L (intrinsicFrontier ℝ P) = K ∧
      (∀ s ∈ L.faces, s = {c} ∨ ∃ t ∈ K.faces, s ⊆ insert c t) := by
  obtain ⟨j, hjr, hj0, hjP, hQconv, hQcomp, hQ0, hjfront⟩ := exists_intrinsic_chart_at P hP hC c hc
  let D := (affineSpan ℝ P).direction
  let Q : Set D := j ⁻¹' P
  let f := j.toAffineMap
  have hf : Function.Injective f := j.injective
  have hRange : K.space ⊆ range f := by
    change K.space ⊆ range j
    rw [hBd, ← hjfront]
    exact image_subset_range _ _
  let B := simplicialComplexAffinePullback K f hf
  have hB : B.space = frontier Q := by
    rw [simplicialComplexAffinePullback_space K f hf hRange, hBd, ← hjfront]
    exact preimage_image_eq _ hf
  have hBs : boundaryFacesSubordinate Q B := by
    intro s hs
    obtain ⟨G, hG, hsG⟩ := hSub (s.image f) hs
    have hImageG : j '' (j ⁻¹' G) = G := image_preimage_eq_of_subset
      (by rw [hjr]; exact hG.2.2.subset.trans (subset_affineSpan ℝ P))
    have hne : (f ⁻¹' G).Nonempty := by
      obtain ⟨z, hz⟩ := hG.1
      rw [← hImageG] at hz
      obtain ⟨u, hu, _⟩ := hz
      exact ⟨u, hu⟩
    have hProper : f ⁻¹' G ≠ Q := by
      intro he
      apply hG.2.1
      calc
        G = j '' (f ⁻¹' G) := hImageG.symm
        _ = P := he ▸ hjP
    refine ⟨f ⁻¹' G, ⟨hne, hProper, isExposed_affine_preimage_of_image_eq f hf hjP hG.2.2⟩, ?_⟩
    intro x hx
    exact hsG (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  let C := coneComplex hQconv hQ0 B hBs
  let L := simplicialComplexAffineImage C f hf
  have hL : L.space = P := by
    rw [simplicialComplexAffineImage_space, coneComplex_space_eq_body hQconv hQcomp hQ0 B hBs hB]
    exact hjP
  have hLf : L.faces.Finite := simplicialComplexAffineImage_finite_faces _ _ _
    (coneComplex_finite_faces hQconv hQ0 B hBs (simplicialComplexAffinePullback_finite_faces K f hf hK))
  refine ⟨L, hL, hLf, ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨hs, hsF⟩
      obtain ⟨t, ht, rfl⟩ := (simplicialComplexAffineImage_mem_faces C f hf s).mp hs
      have htF : (t : Set D) ⊆ frontier Q := by
        intro x hx
        have hfx := hsF (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        rw [← hjfront] at hfx
        obtain ⟨y, hy, hxy⟩ := hfx
        exact hf hxy ▸ hy
      exact (coneComplex_boundary_faces_iff hQconv hQ0 B hBs t).mp ⟨ht, htF⟩
    · intro hs
      have hsRange : (s : Set E) ⊆ range f := (K.subset_space hs).trans hRange
      obtain ⟨t, ht⟩ := finite_vertices_lift f hf s hsRange
      have htB : t ∈ B.faces := by change t.image f ∈ K.faces; rwa [ht]
      refine ⟨?_, fun x hx => hBd ▸ K.subset_space hs hx⟩
      have hface := simplicialComplexAffineImage_image_face C f hf (coneComplex_contains_base hQconv hQ0 B hBs htB)
      rwa [ht] at hface
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := (simplicialComplexAffineImage_mem_faces C f hf s).mp hs
    obtain ⟨hne, u, htu⟩ := (coneComplex_mem_faces hQconv hQ0 B hBs t).mp ht
    cases u with
    | none =>
      have he : t = {0} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨hne, fun x hx => Finset.mem_singleton.mp (htu hx)⟩
      left
      rw [he, Finset.image_singleton]
      exact congrArg (fun x : E => ({x} : Finset E)) hj0
    | some u =>
      right
      refine ⟨u.val.image f, u.property, ?_⟩
      have hImg := Finset.image_subset_image htu (f := f)
      simpa only [coneCellVertices, Finset.image_insert, show f 0 = c from hj0] using hImg

end RitzMain.Geometry.SmoothCut
