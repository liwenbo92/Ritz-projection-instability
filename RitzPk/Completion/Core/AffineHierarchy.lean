import RitzPk.Analysis.Refinement
import RitzMain.Realization.ExactBoundaryHullCover
import RitzMain.Realization.BoundaryFittedMeshMetrics
import RitzMain.Realization.ScaleSelection

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set
open RitzMain.Geometry.OrderedRefinement

variable {d : ℕ}

structure AffineHierarchy (Ω : TopologicalSpace.Opens (E d)) (initial : BoundaryFittedMesh Ω) where
  mesh : ℕ → BoundaryFittedMesh Ω
  (a b shape : ℝ)
  a_pos : 0 < a
  b_pos : 0 < b
  shape_pos : 0 < shape
  shapeBound : ∀ m, (mesh m).ShapeBound shape
  diameter : ∀ m (s : simplicialTopCells (mesh m).complex),
    a * dyadic m ≤ Metric.diam (simplicialTopCellHull (mesh m).complex s) ∧
    Metric.diam (simplicialTopCellHull (mesh m).complex s) ≤ b * dyadic m
  initialSubdivision : ∀ m, AffineSubdivision
    (fun _ : simplicialTopCells initial.complex => 1)
    (simplicialTopCellHull initial.complex)
    (fun _ : simplicialTopCells (mesh m).complex => 1)
    (simplicialTopCellHull (mesh m).complex)

/-- Literal refinement of an actual boundary-fitted mesh. This definition
uses the original boundaryHullCover adapter, including lower-dimensional
crack faces; regular-open replacement is neither assumed nor performed. -/
def affineRefinedMesh (Ω : TopologicalSpace.Opens (E d)) (M : BoundaryFittedMesh Ω)
    (N : ℕ) (hN : 0 < N) : BoundaryFittedMesh Ω where
  complex := exactOrderedBackground M.complex M.finite_faces N hN
  finite_faces := exactOrderedBackground_finite M.complex M.finite_faces N hN
  carrier_eq := exactOrderedBackground_space Ω M.complex M.finite_faces M.carrier_eq N hN
  interior_fit := by
    intro s
    exact exactOrderedBackground_fullFaceInterior M.complex M.finite_faces
      (fun t ht hcard => M.interior_fit ⟨t, ht, hcard⟩) N hN
      s.val s.property.1 s.property.2
  boundary_fit := by
    intro x hx
    have hB : boundaryHullCover Ω M.complex := by
      intro y hy
      obtain ⟨s, hs, hys, hfrontier⟩ := M.boundary_fit y hy
      exact ⟨s, hs, hfrontier, hys⟩
    obtain ⟨s, hs, hfrontier, hxs⟩ :=
      exactOrderedBackground_boundaryHullCover Ω M.complex M.finite_faces
        M.carrier_eq hB N hN x hx
    exact ⟨s, hs, hxs, hfrontier⟩

/-- Every whole fine cell lies in one original whole simplex. The assertion
concerns actual cell carriers, not just containment of quadrature points. -/
theorem affineRefinedMesh_cell_subset (Ω : TopologicalSpace.Opens (E d))
    (M : BoundaryFittedMesh Ω) (N : ℕ) (hN : 0 < N)
    (s : simplicialTopCells (affineRefinedMesh Ω M N hN).complex) :
    ∃ t : simplicialTopCells M.complex,
      simplicialTopCellHull (affineRefinedMesh Ω M N hN).complex s ⊆
        simplicialTopCellHull M.complex t := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite M.complex M.finite_faces).fintype
  obtain ⟨t, ht⟩ := globallyRefinedComplex_face_subset_macro
    (physicalTopCellBasis M.complex) (physicalTopCellBasis_inter M.complex)
    N hN s.val s.property.1
  refine ⟨t, ?_⟩
  simpa only [range_physicalTopCellBasis, simplicialTopCellHull] using ht

/-- The old-to-fine subdivision is geometric and therefore valid for any
later degree inclusion. It does not contain a Ritz or instability field. -/
def affineRefinedMesh_subdivision (Ω : TopologicalSpace.Opens (E d))
    (M : BoundaryFittedMesh Ω) (N : ℕ) (hN : 0 < N) :
    AffineSubdivision
      (fun _ : simplicialTopCells M.complex => 1)
      (simplicialTopCellHull M.complex)
      (fun _ : simplicialTopCells (affineRefinedMesh Ω M N hN).complex => 1)
      (simplicialTopCellHull (affineRefinedMesh Ω M N hN).complex) where
  parent s := (affineRefinedMesh_cell_subset Ω M N hN s).choose
  subset s := (affineRefinedMesh_cell_subset Ω M N hN s).choose_spec
  degree _ := le_rfl

/-- Construct a complete finite-template hierarchy of the supplied mesh.
The original type is retained, including its bounded/nonempty domain inputs;
the reused geometry is in fact independent of these last two hypotheses. -/
theorem exists_affineHierarchy (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (M : BoundaryFittedMesh Ω) :
    Nonempty (AffineHierarchy Ω M) := by
  obtain ⟨a, b, κ, ha, hb, hκ, hbounds⟩ :=
    exists_exactOrderedBackground_physical_bounds (show 0 < d by omega)
      M.complex M.finite_faces
  have hresolution (m : ℕ) : 0 < (2 : ℕ)^m := pow_pos (by decide) m
  have hdyadic (m : ℕ) : (((2 : ℕ)^m : ℕ) : ℝ)⁻¹ = dyadic m := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, dyadic, one_div, inv_pow]
  let meshes : ℕ → BoundaryFittedMesh Ω :=
    fun m => affineRefinedMesh Ω M (2^m) (hresolution m)
  refine ⟨{
    mesh := meshes
    a := a
    b := b
    shape := κ
    a_pos := ha
    b_pos := hb
    shape_pos := hκ
    shapeBound := ?_
    diameter := ?_
    initialSubdivision := fun m =>
      affineRefinedMesh_subdivision Ω M (2^m) (hresolution m) }⟩
  · intro m s
    exact (hbounds (2^m) (hresolution m)).2 s.val s.property.1 s.property.2
  · intro m s
    have hs := (hbounds (2^m) (hresolution m)).1 s.val s.property.1 s.property.2
    simpa only [hdyadic m, simplicialTopCellHull] using hs

end RitzPk.Completion
