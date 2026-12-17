import RitzPk.Analysis.FullAffinePk
import RitzMain.Analysis.SimplicialRitz

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set

variable {d : ℕ}

def simplicialFullPk (Ω : TopologicalSpace.Opens (E d)) (k : ℕ)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) : Submodule ℝ (H01 Ω) :=
  fullAffinePk Ω k (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R)

theorem simplicialFullPk_finiteDimensional (Ω : TopologicalSpace.Opens (E d)) (k : ℕ)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) : FiniteDimensional ℝ (simplicialFullPk Ω k R) := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullAffinePk_finiteDimensional Ω k (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R)
    (simplicialTopCellHull_ae_cover Ω R hfinite hspace)

theorem mem_simplicialFullPk_iff (Ω : TopologicalSpace.Opens (E d)) (k : ℕ)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (u : H01 Ω) :
    u ∈ simplicialFullPk Ω k R ↔
      ∀ s ∈ R.faces, s.card = d+1 → ∃ c : Coefficients d k,
        H01_value Ω u =ᵐ[volume.restrict (convexHull ℝ (s : Set (E d)))] evalPolynomial c := by
  change u ∈ fullAffineP Ω (fun _ => k) (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R) ↔ _
  rw [mem_fullAffineP_iff]
  constructor
  · intro hu s hs hcard
    exact hu ⟨s,hs,hcard⟩
  · intro hu s
    exact hu s.val s.property.1 s.property.2

theorem mem_simplicialFullPk_iff_interior (Ω : TopologicalSpace.Opens (E d)) (k : ℕ)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (u : H01 Ω) :
    u ∈ simplicialFullPk Ω k R ↔
      ∀ s ∈ R.faces, s.card = d+1 → ∃ c : Coefficients d k,
        H01_value Ω u =ᵐ[volume.restrict (interior (convexHull ℝ (s : Set (E d))))] evalPolynomial c := by
  rw [mem_simplicialFullPk_iff]
  constructor
  · intro hu s hs hcard
    obtain ⟨c,hc⟩ := hu s hs hcard
    exact ⟨c,(convex_ae_restrict_iff_interior _ (convex_convexHull ℝ _) _ _).mp hc⟩
  · intro hu s hs hcard
    obtain ⟨c,hc⟩ := hu s hs hcard
    exact ⟨c,(convex_ae_restrict_iff_interior _ (convex_convexHull ℝ _) _ _).mpr hc⟩

end RitzPk
