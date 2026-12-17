import RitzMain.Analysis.SimplicialRitz
import RitzMain.Realization.H01SmoothScalarComposition
import RitzMain.Geometry.PhysicalInradius
import Mathlib.Topology.Order.Compact

/-! Actual boundary fitting and physical extrema of the top-cell diameters. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open Set MeasureTheory RitzMain.Geometry
open scoped Distributions ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure BoundaryFittedMesh (Ω : TopologicalSpace.Opens (E d)) where
  complex : _root_.Geometry.SimplicialComplex ℝ (E d)
  finite_faces : complex.faces.Finite
  carrier_eq : complex.space = closure (Ω : Set (E d))
  interior_fit : ∀ s : simplicialTopCells complex, interior (simplicialTopCellHull complex s) ⊆ Ω
  boundary_fit : ∀ x ∈ frontier (Ω : Set (E d)), ∃ s ∈ complex.faces,
    x ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ frontier (Ω : Set (E d))

namespace BoundaryFittedMesh

def diameterValues (M : BoundaryFittedMesh Ω) : Set ℝ :=
  range (fun s : simplicialTopCells M.complex => Metric.diam (simplicialTopCellHull M.complex s))

def minDiameter (M : BoundaryFittedMesh Ω) : ℝ := sInf M.diameterValues

def maxDiameter (M : BoundaryFittedMesh Ω) : ℝ := sSup M.diameterValues

def ShapeBound (M : BoundaryFittedMesh Ω) (κ : ℝ) : Prop :=
  ∀ s : simplicialTopCells M.complex,
    let S := simplicialTopCellHull M.complex s
    0 < physicalInradius S ∧ Metric.diam S / physicalInradius S ≤ κ

theorem diameterValues_finite (M : BoundaryFittedMesh Ω) : M.diameterValues.Finite := by
  classical
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite M.complex M.finite_faces).fintype
  exact finite_range _

theorem diameterValues_nonempty (M : BoundaryFittedMesh Ω) (hΩ : (Ω : Set (E d)).Nonempty) :
    M.diameterValues.Nonempty := by
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨s, -⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover Ω M.complex M.finite_faces M.carrier_eq hx)
  exact ⟨_, mem_range_self s⟩

theorem minDiameter_isLeast (M : BoundaryFittedMesh Ω) (hΩ : (Ω : Set (E d)).Nonempty) :
    IsLeast M.diameterValues M.minDiameter := by
  obtain ⟨x, hx⟩ := M.diameterValues_finite.isCompact.exists_isLeast (M.diameterValues_nonempty hΩ)
  change IsLeast M.diameterValues (sInf M.diameterValues)
  rw [hx.csInf_eq]
  exact hx

theorem maxDiameter_isGreatest (M : BoundaryFittedMesh Ω) (hΩ : (Ω : Set (E d)).Nonempty) :
    IsGreatest M.diameterValues M.maxDiameter := by
  obtain ⟨x, hx⟩ := M.diameterValues_finite.isCompact.exists_isGreatest (M.diameterValues_nonempty hΩ)
  change IsGreatest M.diameterValues (sSup M.diameterValues)
  rw [hx.csSup_eq]
  exact hx

theorem diameter_extrema_bounds (M : BoundaryFittedMesh Ω) (hΩ : (Ω : Set (E d)).Nonempty)
    (a b : ℝ)
    (h : ∀ s : simplicialTopCells M.complex,
      a ≤ Metric.diam (simplicialTopCellHull M.complex s) ∧
        Metric.diam (simplicialTopCellHull M.complex s) ≤ b) :
    M.minDiameter ≤ M.maxDiameter ∧ a ≤ M.minDiameter ∧ M.maxDiameter ≤ b := by
  have hmin := M.minDiameter_isLeast hΩ
  have hmax := M.maxDiameter_isGreatest hΩ
  refine ⟨hmax.2 hmin.1, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hmin.1
    exact hs ▸ (h s).1
  · obtain ⟨s, hs⟩ := hmax.1
    exact hs ▸ (h s).2

def inputENorm (ψ : TestFunction Ω ℝ ⊤) : ℝ≥0∞ :=
  eLpNorm (ψ : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d)))

def projectedNorm (M : BoundaryFittedMesh Ω) (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (ψ : TestFunction Ω ℝ ⊤) : ℝ :=
  (eLpNorm (H01_value Ω (simplicialRitz hd Ω hΩ M.complex M.finite_faces M.carrier_eq (H01_test Ω ψ)))
    ∞ (volume.restrict (Ω : Set (E d)))).toReal

end BoundaryFittedMesh
end RitzMain.Analysis.Sobolev
