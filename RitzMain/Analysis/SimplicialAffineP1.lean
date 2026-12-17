import RitzMain.Analysis.FullAffineP1Space
import RitzMain.Geometry.FiniteDomainComplexPurity
import Mathlib.Analysis.Convex.Measure

/-!
The full H01 affine P1 space on actual physical top cells of a finite complex.

For an actual finite geometric simplicial complex filling the closure of an
open set, the proved purity theorem supplies coverage by its full-dimensional
faces. Every cell is the actual convex hull of its finite physical vertices,
so compactness supplies boundedness and measurability. The general full P1
finite-dimensionality theorem can therefore be instantiated without a cell
cover or cell-integrability witness as an ordinary input. Convex frontier
nullness identifies the closed-cell and cell-interior AE affine predicates.
The H01 closure is retained literally; no extra nodal welding or regularity
of the domain is imposed.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

def simplicialTopCells (R : _root_.Geometry.SimplicialComplex ℝ (E d)) : Set (Finset (E d)) :=
  {s ∈ R.faces | s.card = d + 1}

theorem simplicialTopCells_finite (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hfinite : R.faces.Finite) : (simplicialTopCells R).Finite :=
  hfinite.subset (fun _ hs => hs.1)

def simplicialTopCellHull (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (s : simplicialTopCells R) : Set (E d) := convexHull ℝ (s.val : Set (E d))

theorem simplicialTopCellHull_isCompact (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (s : simplicialTopCells R) : IsCompact (simplicialTopCellHull R s) :=
  s.val.finite_toSet.isCompact_convexHull ℝ

theorem simplicialTopCellHull_measurableSet (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (s : simplicialTopCells R) : MeasurableSet (simplicialTopCellHull R s) :=
  (simplicialTopCellHull_isCompact R s).isClosed.measurableSet

theorem simplicialTopCellHull_isBounded (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (s : simplicialTopCells R) : Bornology.IsBounded (simplicialTopCellHull R s) :=
  (simplicialTopCellHull_isCompact R s).isBounded

/-- Actual common-face geometry and finite-complex purity derive top-cell
coverage for every open-set closure, without Ω = interior (closure Ω). -/
theorem simplicialTopCellHull_cover (Ω : TopologicalSpace.Opens (E d))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) :
    (Ω : Set (E d)) ⊆ ⋃ s : simplicialTopCells R, simplicialTopCellHull R s := by
  intro x hx
  have hxR : x ∈ R.space := by
    rw [hspace]
    exact subset_closure hx
  have hcover := RitzMain.Geometry.Collar.finite_complex_space_eq_union_full_faces_of_open_closure
    R hfinite (Ω : Set (E d)) Ω.isOpen hspace
  rw [hcover] at hxR
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hxR
  have hsTop : s ∈ simplicialTopCells R := by
    refine ⟨hs.1, ?_⟩
    simpa only [E, finrank_euclideanSpace_fin] using hs.2
  exact mem_iUnion.mpr ⟨⟨s, hsTop⟩, hxs⟩

/-- Convex frontiers have actual Lebesgue measure zero, so restriction to
the convex set and its interior gives the same measure, including null cells. -/
theorem convex_restrictVolume_eq_interior (S : Set (E d)) (hS : Convex ℝ S) :
    volume.restrict S = volume.restrict (interior S) :=
  Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hS.addHaar_frontier volume)).symm

theorem convex_ae_restrict_iff_interior (S : Set (E d)) (hS : Convex ℝ S) (f g : E d → ℝ) :
    f =ᵐ[volume.restrict S] g ↔ f =ᵐ[volume.restrict (interior S)] g := by
  rw [convex_restrictVolume_eq_interior S hS]

/-- The FULL space uses the actual top-cell hulls and their derived measure
data. No selected nodal span or supplied cell-cover predicate enters it. -/
def simplicialFullP1 (Ω : TopologicalSpace.Opens (E d))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) : Submodule ℝ (H01 Ω) :=
  fullP1 Ω (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R)

theorem mem_simplicialFullP1_iff (Ω : TopologicalSpace.Opens (E d))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (u : H01 Ω) :
    u ∈ simplicialFullP1 Ω R ↔
      ∀ s ∈ R.faces, s.card = d + 1 → ∃ a : E d →ᵃ[ℝ] ℝ,
        H01_value Ω u =ᵐ[volume.restrict (convexHull ℝ (s : Set (E d)))] a := by
  change u ∈ fullP1 Ω (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R) ↔ _
  rw [mem_fullP1_iff_affineMap]
  constructor
  · intro hu s hs hcard
    exact hu ⟨s, hs, hcard⟩
  · intro hu s
    exact hu s.val s.property.1 s.property.2

/-- The same full P1 space has precisely the desired AE affine restrictions
on the ordinary interiors of the actual full-dimensional physical cells. -/
theorem mem_simplicialFullP1_iff_interior (Ω : TopologicalSpace.Opens (E d))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (u : H01 Ω) :
    u ∈ simplicialFullP1 Ω R ↔
      ∀ s ∈ R.faces, s.card = d + 1 → ∃ a : E d →ᵃ[ℝ] ℝ,
        H01_value Ω u =ᵐ[volume.restrict (interior (convexHull ℝ (s : Set (E d))))] a := by
  rw [mem_simplicialFullP1_iff]
  constructor
  · intro hu s hs hcard
    obtain ⟨a, ha⟩ := hu s hs hcard
    exact ⟨a, (convex_ae_restrict_iff_interior _ (convex_convexHull ℝ _) _ _).mp ha⟩
  · intro hu s hs hcard
    obtain ⟨a, ha⟩ := hu s hs hcard
    exact ⟨a, (convex_ae_restrict_iff_interior _ (convex_convexHull ℝ _) _ _).mpr ha⟩

/-- A finite actual simplicial filling alone supplies every geometric input
to finite-dimensionality of the FULL H01 affine P1 space. -/
theorem simplicialFullP1_finiteDimensional (Ω : TopologicalSpace.Opens (E d))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) :
    FiniteDimensional ℝ (simplicialFullP1 Ω R) := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullP1_finiteDimensional_of_cover Ω (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R)
    (simplicialTopCellHull_cover Ω R hfinite hspace)

end RitzMain.Analysis.Sobolev
