import RitzMain.Geometry.MacroSimplexReplacement

/-!
Exact retention of the filling on every region inside the removed macro.

The old complex's geometric intersection rule puts the intersection of every
retained old simplex with the full macro into a proper vertex face. Hence the
retained old space misses the macro interior, and restriction of the actual
replacement to any subset of that interior agrees literally with restriction
of the filling. No old-face disjointness or seed-retention premise is used.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- The actual old common-vertex-face rule forces every retained old simplex
to meet the full macro only on its boundary. -/
theorem macro_old_face_inter_subset_frontier
    (K : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hmacro : basisCellVertices b ∈ K.faces)
    {t : Finset E} (ht : t ∈ K.faces) (htneq : t ≠ basisCellVertices b) :
    convexHull ℝ (t : Set E) ∩ convexHull ℝ (range b) ⊆
      frontier (convexHull ℝ (range b)) := by
  classical
  let u := basisCellVertices b ∩ t
  have hu : u ⊆ basisCellVertices b := Finset.inter_subset_left
  have huneq : u ≠ basisCellVertices b := by
    intro heq
    apply htneq
    apply Eq.symm
    apply (basis_macro_mem_facets K b hmacro).2 ht
    rw [← heq]
    exact Finset.inter_subset_right
  have hufront := simplex_finset_vertex_face_subset_frontier b u hu huneq
  rintro x ⟨hxt, hxS⟩
  have hxmacro : x ∈ convexHull ℝ (basisCellVertices b : Set E) := by
    rwa [coe_basisCellVertices]
  have hxu : x ∈ convexHull ℝ (u : Set E) := by
    simpa only [u, Finset.coe_inter] using
      K.inter_subset_convexHull hmacro ht ⟨hxmacro, hxt⟩
  exact hufront hxu

/-- Removing only the full macro leaves no old space in its ordinary interior.
The statement also covers the zero-dimensional full simplex. -/
theorem removeMacroComplex_space_disjoint_interior
    (K : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hmacro : basisCellVertices b ∈ K.faces) :
    Disjoint
      (removeMacroComplex K (basisCellVertices b) (basis_macro_mem_facets K b hmacro)).space
      (interior (convexHull ℝ (range b))) := by
  apply Set.disjoint_left.mpr
  intro x hxOld hxInt
  obtain ⟨t, ht, hxt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxOld
  have hxFront := macro_old_face_inter_subset_frontier K b hmacro ht.1 ht.2
    ⟨hxt, interior_subset hxInt⟩
  exact hxFront.2 hxInt

theorem removeMacroComplex_space_inter_interior_eq_empty
    (K : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hmacro : basisCellVertices b ∈ K.faces) :
    (removeMacroComplex K (basisCellVertices b) (basis_macro_mem_facets K b hmacro)).space ∩
      interior (convexHull ℝ (range b)) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (removeMacroComplex_space_disjoint_interior K b hmacro)

section Replacement

variable (K : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hmacro : basisCellVertices b ∈ K.faces)
    (R : _root_.Geometry.SimplicialComplex ℝ E)
    (hRspace : R.space = convexHull ℝ (range b))
    (hRboundary : restrictComplex R (frontier (convexHull ℝ (range b))) = simplexBoundaryComplex b)

/-- Every prescribed core lying inside the macro keeps exactly the filling's
literal induced restriction after replacement in the original complex. -/
theorem replaceMacroComplex_restrict_interior_region {H : Set E}
    (hH : H ⊆ interior (convexHull ℝ (range b))) :
    restrictComplex (replaceMacroComplex K b hmacro R hRspace hRboundary) H =
      restrictComplex R H := by
  ext t
  constructor
  · rintro ⟨⟨htK, htneq⟩ | htR, htH⟩
    · obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces htK
      have hxOld : x ∈
          (removeMacroComplex K (basisCellVertices b) (basis_macro_mem_facets K b hmacro)).space :=
        (removeMacroComplex K (basisCellVertices b) (basis_macro_mem_facets K b hmacro)).subset_space
          ⟨htK, htneq⟩ hx
      exact False.elim (Set.disjoint_left.mp
        (removeMacroComplex_space_disjoint_interior K b hmacro) hxOld (hH (htH hx)))
    · exact ⟨htR, htH⟩
  · rintro ⟨htR, htH⟩
    exact ⟨Or.inr htR, htH⟩

theorem replaceMacroComplex_restrict_interior :
    restrictComplex (replaceMacroComplex K b hmacro R hRspace hRboundary)
      (interior (convexHull ℝ (range b))) =
      restrictComplex R (interior (convexHull ℝ (range b))) :=
  replaceMacroComplex_restrict_interior_region K b hmacro R hRspace hRboundary Subset.rfl

end Replacement

end
end RitzMain.Geometry.Collar
