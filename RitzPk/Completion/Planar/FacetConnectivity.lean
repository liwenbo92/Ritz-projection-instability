import RitzPk.Completion.Planar.GeometryData
import RitzPk.Completion.Core.FacetChartAdapters
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Card

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set

/-- A two-vertex physical edge has a point in its hull away from both
endpoints. This chooses a strict midpoint of the actual vertices. -/
theorem two_vertex_hull_has_nonvertex (e : Finset (E 2)) (he : e.card = 2) :
    ∃ x : E 2, x ∈ convexHull ℝ (e : Set (E 2)) ∧ x ∉ (e : Set (E 2)) := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
  refine ⟨midpoint ℝ a b, ?_, ?_⟩
  · exact (convex_convexHull ℝ _).midpoint_mem
      (subset_convexHull ℝ _ (by simp : a ∈ ({a, b} : Finset (E 2))))
      (subset_convexHull ℝ _ (by simp : b ∈ ({a, b} : Finset (E 2))))
  · simp [hab]

namespace PhysicalModel
variable {alpha : ℝ} {p : Parameters} (R : PhysicalModel alpha p)

/-- The model's whole-edge graph is converted to the actual analytic
facet relation. The proof preserves the same cells and actual open frame;
it does not replace edge connectivity by vertex incidence. -/
theorem analyticFacet_connected (i j : R.geometry.Cell) :
    Relation.ReflTransGen (InteriorFacetLink R.geometry.frame R.geometry.cells) i j := by
  have edge (a b : R.geometry.Cell)
      (h : ∃ e : Finset (E 2), e ∈ R.geometry.frameMesh.complex.faces ∧
        e.card = 2 ∧ e ⊆ a.val ∧ e ⊆ b.val ∧
        (convexHull ℝ (e : Set (E 2)) \ (e : Set (E 2))) ⊆
          (R.geometry.frame : Set (E 2))) :
      Relation.ReflTransGen (InteriorFacetLink R.geometry.frame R.geometry.cells) a b := by
    by_cases hab : a = b
    · subst b
      exact .refl
    · obtain ⟨e, he, hcard, hea, heb, hinside⟩ := h
      obtain ⟨x, hx, hxv⟩ := two_vertex_hull_has_nonvertex e hcard
      exact .single (interiorFacetLink_of_common_facet_point (m := 1)
        R.geometry.frameMesh R.geometry.frame hab e he hcard hea heb x hx
        (hinside ⟨hx, hxv⟩))
  have h := R.facetConnected i j
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.trans (edge _ _ hbc)

end PhysicalModel
end RitzPk.Completion.Planar
