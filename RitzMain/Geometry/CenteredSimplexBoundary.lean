import RitzMain.Geometry.SimplexBoundaryComplex
import RitzMain.Geometry.SimplexAnnulusCover
import RitzMain.Geometry.SimplicialComplexAffineTransport

/-! Centering uses the actual centroid translation and preserves the literal
unrefined original simplex boundary. No deformation of the core is used. -/

set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

def centeredMacroBasis (b : AffineBasis (Fin (d + 1)) ℝ E) :
    AffineBasis (Fin (d + 1)) ℝ E := (-simplexHostCenter b) +ᵥ b

theorem centeredMacroBasis_apply (b : AffineBasis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) :
    centeredMacroBasis b i = b i - simplexHostCenter b := by
  change -simplexHostCenter b + b i = _
  abel

theorem centeredMacroBasis_hull (b : AffineBasis (Fin (d + 1)) ℝ E) :
    convexHull ℝ (range (centeredMacroBasis b)) =
      convexHull ℝ (simplexCenteredVertices b : Set E) := by
  rw [coe_simplexCenteredVertices]
  congr 1
  ext x
  simp only [mem_range, centeredMacroBasis_apply]

theorem zero_mem_interior_centeredMacroBasis (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (0 : E) ∈ interior (convexHull ℝ (range (centeredMacroBasis b))) := by
  rw [centeredMacroBasis_hull]
  exact zero_mem_interior_simplexCenteredHull b

theorem centeredMacroBasis_translate (b : AffineBasis (Fin (d + 1)) ℝ E)
    (i : Fin (d + 1)) : simplexAnnulusTranslation b (centeredMacroBasis b i) = b i := by
  rw [centeredMacroBasis_apply, simplexAnnulusTranslation_apply]
  module

theorem centeredMacroBasis_image_vertices (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (basisCellVertices (centeredMacroBasis b)).image (simplexAnnulusTranslation b) =
      basisCellVertices b := by
  classical
  apply Finset.coe_injective
  rw [Finset.coe_image, coe_basisCellVertices, coe_basisCellVertices]
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (centeredMacroBasis_translate b i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨centeredMacroBasis b i, mem_range_self i, centeredMacroBasis_translate b i⟩

/-- The finite faces after the actual centroid translation are precisely
the original proper vertex faces, rather than a boundary subdivision. -/
theorem centeredMacroBoundary_image (b : AffineBasis (Fin (d + 1)) ℝ E) :
    simplicialComplexAffineImage (simplexBoundaryComplex (centeredMacroBasis b))
      (simplexAnnulusTranslation b).toAffineEquiv.toAffineMap
      (simplexAnnulusTranslation b).injective = simplexBoundaryComplex b := by
  classical
  let f := simplexAnnulusTranslation b
  have hV : (basisCellVertices (centeredMacroBasis b)).image f = basisCellVertices b :=
    centeredMacroBasis_image_vertices b
  have himage (s : Finset E) (hs : s ∈ (simplexBoundaryComplex (centeredMacroBasis b)).faces) :
      s.image f ∈ (simplexBoundaryComplex b).faces := by
    refine (simplexBoundaryComplex_mem_faces b _).mpr
      ⟨hs.1.image f, ?_, ?_⟩
    · rw [← hV]
      exact Finset.image_subset_image hs.2.1
    · intro heq
      apply hs.2.2
      exact Finset.image_injective f.injective (heq.trans hV.symm)
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact himage s hs
  · intro ht
    let s := t.image f.symm
    have hsimage : s.image f = t := by
      ext x
      simp [s]
    have hsV : s ⊆ basisCellVertices (centeredMacroBasis b) := by
      apply (Finset.image_subset_image_iff f.injective).mp
      rw [hsimage, hV]
      exact ht.2.1
    have hsneq : s ≠ basisCellVertices (centeredMacroBasis b) := by
      intro heq
      apply ht.2.2
      rw [← hsimage, heq, hV]
    exact ⟨s, ⟨ht.1.image f.symm, hsV, hsneq⟩, hsimage⟩

end
end RitzMain.Geometry.Collar
