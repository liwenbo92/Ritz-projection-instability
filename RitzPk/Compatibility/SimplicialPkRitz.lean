import RitzPk.Compatibility.TrustedAffineAdapter
import RitzPk.Compatibility.DegreeOne

/-! Exact and inner actual simplicial operators, and their degree-one
identifications. These consumers follow the small A3a adapter. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
variable {d : ℕ}

def simplicialPkRitz (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) : H01 Ω →L[ℝ] H01 Ω := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullAffinePkRitz hd Ω hΩ k (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R)
    (simplicialTopCellHull_ae_cover Ω R hfinite hspace)

theorem simplicialPkRitz_mem (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (w : H01 Ω) :
    simplicialPkRitz hd Ω hΩ k R hfinite hspace w ∈ simplicialFullPk Ω k R := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullAffinePRitz_mem hd Ω hΩ (fun _ => k) _ _ _ (simplicialTopCellHull_ae_cover Ω R hfinite hspace) w

theorem simplicialPkRitz_variational (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (w : H01 Ω) (v : simplicialFullPk Ω k R) :
    H01_dirichlet Ω (simplicialPkRitz hd Ω hΩ k R hfinite hspace w) (v : H01 Ω) =
      H01_dirichlet Ω w (v : H01 Ω) := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullAffinePRitz_variational hd Ω hΩ (fun _ => k) _ _ _ (simplicialTopCellHull_ae_cover Ω R hfinite hspace) w v

theorem simplicialFullPk_one_eq (Ω : TopologicalSpace.Opens (E d))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) :
    simplicialFullPk Ω 1 R = simplicialFullP1 Ω R := by
  unfold simplicialFullPk simplicialFullP1
  exact fullAffinePk_one_eq Ω _ _ _

theorem simplicialPkRitz_one_eq (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) :
    simplicialPkRitz hd Ω hΩ 1 R hfinite hspace = simplicialRitz hd Ω hΩ R hfinite hspace := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullAffinePkRitz_one_eq hd Ω hΩ _ _ _ _

def innerSimplicialFullPk (D Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω) (k : ℕ)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) : Submodule ℝ (H01 Ω) :=
  extendedTrial D Ω h (simplicialFullPk D k R)

def innerSimplicialPkRitz (hd : 2 ≤ d) (D Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (hD : Bornology.IsBounded (D : Set (E d))) (k : ℕ)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (D : Set (E d))) : H01 Ω →L[ℝ] H01 Ω := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact innerAffinePRitz hd D Ω h hD (fun _ => k) (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R)
    (simplicialTopCellHull_ae_cover D R hfinite hspace)

theorem innerSimplicialFullPk_one_eq (D Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) :
    innerSimplicialFullPk D Ω h 1 R = innerSimplicialFullP1 D Ω h R := by
  unfold innerSimplicialFullPk innerSimplicialFullP1 extendedTrial
  rw [simplicialFullPk_one_eq]

theorem innerSimplicialPkRitz_one_eq (hd : 2 ≤ d) (D Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hD : Bornology.IsBounded (D : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (D : Set (E d))) :
    innerSimplicialPkRitz hd D Ω h hD 1 R hfinite hspace = innerSimplicialRitz hd Ω hΩ D h R hfinite hspace := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact innerAffinePRitz_one_eq hd Ω D hΩ h hD _ _ _ _

end RitzPk
