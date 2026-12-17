import RitzMain.Geometry.MacroBoundaryLocality

/-!
Boundary contact estimates on actual full-dimensional cells only.

All geometric contacts are still detected using the entire closed simplex
hull, so vertex-only and edge-only contacts are retained. The cardinality
filter selects the d-dimensional elements, with d tied to the full ambient
affine basis in the replacement theorems. Lower-dimensional complex faces
are not asked to satisfy a diameter-squared boundary estimate.
-/

set_option autoImplicit false
open Set Metric

namespace RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- Full-dimensional contacting cells; contact may consist of a vertex or
an edge and need not contain any full boundary facet. -/
def topCellBoundaryContactFaces (d : ℕ) (U : Set E)
    (K : _root_.Geometry.SimplicialComplex ℝ E) : Set (Finset E) :=
  {s ∈ boundaryContactFaces U K | s.card = d + 1}

section Replacement

variable (K : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hmacro : basisCellVertices b ∈ K.faces)
    (R : _root_.Geometry.SimplicialComplex ℝ E)
    (hRspace : R.space = convexHull ℝ (range b))
    (hRboundary : restrictComplex R (frontier (convexHull ℝ (range b))) = simplexBoundaryComplex b)
    {U : Set E} (hU : IsOpen U) (hmacroU : convexHull ℝ (range b) ⊆ U)

include hU hmacroU

theorem replaceMacroComplex_topCellBoundaryContactFaces :
    topCellBoundaryContactFaces d U (replaceMacroComplex K b hmacro R hRspace hRboundary) =
      topCellBoundaryContactFaces d U K := by
  unfold topCellBoundaryContactFaces
  rw [replaceMacroComplex_boundaryContactFaces K b hmacro R hRspace hRboundary hU hmacroU]

/-- The true boundary is independent of the computational boundary. Only
old full-dimensional contacting cells supply the estimate, and the same
constant and actual physical cell diameter transfer to the new full cells. -/
theorem replaceMacroComplex_topCell_boundary_infDist_le_diam_sq (Ω : Set E) (C : ℝ)
    (hestimate : ∀ s ∈ topCellBoundaryContactFaces d U K,
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ frontier U,
        Metric.infDist x (frontier Ω) ≤ C * Metric.diam (convexHull ℝ (s : Set E)) ^ 2) :
    ∀ s ∈ (replaceMacroComplex K b hmacro R hRspace hRboundary).faces,
      s.card = d + 1 → ∀ x ∈ convexHull ℝ (s : Set E) ∩ frontier U,
        Metric.infDist x (frontier Ω) ≤ C * Metric.diam (convexHull ℝ (s : Set E)) ^ 2 := by
  have htransfer := replaceMacroComplex_boundary_estimate_transfer
    K b hmacro R hRspace hRboundary hU hmacroU
    (fun s x => s.card = d + 1 →
      Metric.infDist x (frontier Ω) ≤ C * Metric.diam (convexHull ℝ (s : Set E)) ^ 2)
    (by
      intro s hs x hx hcard
      exact hestimate s ⟨hs, hcard⟩ x hx)
  intro s hs hcard x hx
  exact htransfer s hs x hx hcard

end Replacement

end
end RitzMain.Geometry.Collar
