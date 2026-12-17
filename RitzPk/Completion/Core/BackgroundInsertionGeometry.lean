import RitzPk.Completion.Core.BackgroundInputs
import RitzPk.Completion.Core.AffineInsertionGeometry

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open Set Metric
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def backgroundMesh (G : AdmissibleRitzBackground Ω) (m : ℕ) :
    BoundaryFittedMesh (backgroundDomain G m) :=
  G.mesh (G.start+m) (Nat.le_add_right _ _)

def backgroundLower (G : AdmissibleRitzBackground Ω) : ℝ :=
  G.a₀ * dyadic G.start

def backgroundUpper (G : AdmissibleRitzBackground Ω) : ℝ :=
  G.b₀ * dyadic G.start

theorem backgroundLower_pos (G : AdmissibleRitzBackground Ω) :
    0 < backgroundLower G := mul_pos G.a₀_pos (dyadic_pos G.start)

theorem backgroundUpper_pos (G : AdmissibleRitzBackground Ω) :
    0 < backgroundUpper G := mul_pos G.b₀_pos (dyadic_pos G.start)

/-- The clock offset is absorbed exactly, without changing any mesh. -/
theorem backgroundMesh_diameter (G : AdmissibleRitzBackground Ω) (m : ℕ)
    (s : simplicialTopCells (backgroundMesh G m).complex) :
    backgroundLower G * dyadic m ≤
      diam (simplicialTopCellHull (backgroundMesh G m).complex s) ∧
    diam (simplicialTopCellHull (backgroundMesh G m).complex s) ≤
      backgroundUpper G * dyadic m := by
  simpa only [backgroundLower, backgroundUpper, dyadic, pow_add, mul_assoc] using!
    G.diameter (G.start+m) (Nat.le_add_right _ _) s

theorem backgroundMesh_shape (G : AdmissibleRitzBackground Ω) (m : ℕ) :
    (backgroundMesh G m).ShapeBound G.κ₀ :=
  G.shape (G.start+m) (Nat.le_add_right _ _)

/-- The ball and its start index are selected once for this exact G.
Whole hosts and their actual inradii are then available at every late m. -/
theorem exists_fixed_background_hosts (G : AdmissibleRitzBackground Ω)
    (hd : 0 < d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ (x : E d) (r : ℝ) (start : ℕ), 0 < r ∧
      IsCompact (closedBall x r) ∧ closedBall x r ⊆ (Ω : Set (E d)) ∧
      ∀ m, start ≤ m →
        closedBall x r ⊆ (backgroundDomain G m : Set (E d)) ∧
        ∃ s : simplicialTopCells (backgroundMesh G m).complex,
          simplicialTopCellHull (backgroundMesh G m).complex s ⊆ ball x r ∧
          backgroundLower G * dyadic m ≤
            diam (simplicialTopCellHull (backgroundMesh G m).complex s) ∧
          diam (simplicialTopCellHull (backgroundMesh G m).complex s) ≤
            backgroundUpper G * dyadic m ∧
          (backgroundLower G / G.κ₀) * dyadic m ≤
            physicalInradius (simplicialTopCellHull (backgroundMesh G m).complex s) := by
  obtain ⟨x, r, m₀, hstart, hr, hballΩ, hhosts⟩ :=
    G.exists_fixed_interior_ball hd hΩ hne
  refine ⟨x, r, m₀, hr, isCompact_closedBall x r, hballΩ, ?_⟩
  intro m hm
  have hactual : m₀ ≤ G.start+m := hm.trans (Nat.le_add_left _ _)
  obtain ⟨hballD, host, hhost⟩ := hhosts (G.start+m) hactual
  refine ⟨hballD, host, hhost, (backgroundMesh_diameter G m host).1,
    (backgroundMesh_diameter G m host).2, ?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ G.κ₀_pos).mpr
  calc
    backgroundLower G * dyadic m ≤
        diam (simplicialTopCellHull (backgroundMesh G m).complex host) :=
      (backgroundMesh_diameter G m host).1
    _ ≤ G.κ₀ * physicalInradius
        (simplicialTopCellHull (backgroundMesh G m).complex host) :=
      (div_le_iff₀ (backgroundMesh_shape G m host).1).mp
        (backgroundMesh_shape G m host).2
    _ = _ := mul_comm _ _

/-- Every contacting full cell is literally unchanged. The proof uses
the whole closed hull's contact, with no positive-face-measure premise. -/
theorem affineReplaceMesh_boundary_contacts
    {D : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh D) (host : simplicialTopCells M.complex)
    (hhost : simplicialTopCellHull M.complex host ⊆ (D : Set (E d)))
    (F : _root_.Geometry.SimplicialComplex ℝ (E d)) (hF : F.faces.Finite)
    (hspace : F.space = convexHull ℝ (range (physicalTopCellBasis M.complex host)))
    (htrace : restrictComplex F
        (frontier (convexHull ℝ (range (physicalTopCellBasis M.complex host)))) =
      simplexBoundaryComplex (physicalTopCellBasis M.complex host)) :
    topCellBoundaryContactFaces d (D : Set (E d))
      (affineReplaceMesh M host hhost F hF hspace htrace).complex =
    topCellBoundaryContactFaces d (D : Set (E d)) M.complex := by
  let b := physicalTopCellBasis M.complex host
  have hbVal : basisCellVertices b = host.val := by
    apply Finset.coe_injective
    rw [coe_basisCellVertices, range_physicalTopCellBasis]
  have hb : basisCellVertices b ∈ M.complex.faces := hbVal.symm ▸ host.property.1
  have hbD : convexHull ℝ (range b) ⊆ (D : Set (E d)) := by
    simpa only [b, range_physicalTopCellBasis, simplicialTopCellHull] using hhost
  exact replaceMacroComplex_topCellBoundaryContactFaces M.complex b hb F
    hspace htrace D.isOpen hbD

end RitzPk.Completion
