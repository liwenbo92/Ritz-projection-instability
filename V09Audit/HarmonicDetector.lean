import RitzPk.Completion.Core.FrameHarmonicKernel
import RitzPk.Geometry.PhysicalCoreFields

noncomputable section
set_option autoImplicit false
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev Completion Set
open scoped Distributions
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

local instance topCells (M : BoundaryFittedMesh Ω) :
    Fintype (simplicialTopCells M.complex) :=
  (simplicialTopCells_finite M.complex M.finite_faces).fintype

/-- Nonnegative tests suffice on every connected fitted triangulation.
The polynomial has no prescribed trace on the boundary. -/
theorem harmonic_detector (hd : 2 ≤ d) (M : BoundaryFittedMesh Ω)
    (hΩ : IsConnected (Ω : Set (E d))) (k : ℕ) (p : meshMatchedPk M k)
    (ht : ∀ φ : TestFunction Ω ℝ ⊤, (∀ x, 0 ≤ φ x) →
      smoothMatchedPair (φ : E d → ℝ) p = 0) :
    ∃ q : totalDegreeSpace d k, polynomialLaplacian q.val = 0 ∧
      ∀ i, (p.val i).val = q.val := by
  obtain ⟨m,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
  have ht' (φ : TestFunction Ω ℝ ⊤) : smoothMatchedPair (φ : E (m+1) → ℝ) p = 0 := by
    by_contra hn
    obtain ⟨ψ,hψ,h⟩ := exists_nonnegative_smooth_detector Ω
      (smoothMatchedTestLinear Ω (simplicialTopCellHull_isCompact M.complex) p) φ hn
    exact h (ht ψ hψ)
  have hL (i) : polynomialLaplacian (p.val i).val = 0 := by
    by_contra hn
    let U : TopologicalSpace.Opens (E (m+1)) :=
      ⟨interior (simplicialTopCellHull M.complex i), isOpen_interior⟩
    obtain ⟨ψ,_,hψ,_,h⟩ := exists_unit_matched_detector_of_nonharmonic_cell Ω U
      (M.interior_fit i) (topCellInterior_nonempty M.complex i)
      (simplicialTopCellHull_measurableSet M.complex) (boundaryFittedTopCells_aeDisjoint M)
      p i interior_subset hn
    exact h (ht ψ fun x => (hψ x).1)
  obtain ⟨x,hx⟩ := hΩ.nonempty
  obtain ⟨s,_⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover Ω M.complex M.finite_faces M.carrier_eq hx)
  refine ⟨p.val s,hL s,fun t => eq_of_facetPath (fun i => (p.val i).val) ?_
    (fullFacet_connected hd M hΩ t s)⟩
  intro i j hij
  obtain ⟨hne,C,U,δ,hU,hδ,ha,hb,ho⟩ := interiorFacetLink_of_interiorFacetAdjacent M hij
  exact C.harmonic_cell_eq_of_two_sided_chart Ω U hU p i j hne
    (simplicialTopCellHull_measurableSet M.complex) (boundaryFittedTopCells_aeDisjoint M)
    hδ ha hb ho (hL i) (hL j) ht'

end RitzPk.V09Audit
end
