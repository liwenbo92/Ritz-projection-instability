import RitzMain.Analysis.SimplicialAffineP1
import RitzMain.Analysis.FullAffineRitz
import RitzMain.Analysis.InnerAffineRitz

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set

variable {d : ℕ}

theorem simplicialTopCellHull_ae_cover (Ω : TopologicalSpace.Opens (E d))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) :
    ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ s : simplicialTopCells R,
      x ∈ simplicialTopCellHull R s :=
  Filter.Eventually.of_forall fun _ hx => mem_iUnion.mp
    (simplicialTopCellHull_cover Ω R hfinite hspace hx)

/-- The actual isotropic full-space Ritz map on a physical simplicial filling. -/
def simplicialRitz (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) : H01 Ω →L[ℝ] H01 Ω := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullP1Ritz hd Ω hΩ (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R)
    (simplicialTopCellHull_ae_cover Ω R hfinite hspace)

theorem simplicialRitz_mem (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (w : H01 Ω) :
    simplicialRitz hd Ω hΩ R hfinite hspace w ∈ simplicialFullP1 Ω R := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullP1Ritz_mem hd Ω hΩ _ _ _ _ w

theorem simplicialRitz_variational (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (w : H01 Ω) (v : simplicialFullP1 Ω R) :
    H01_dirichlet Ω (simplicialRitz hd Ω hΩ R hfinite hspace w) v = H01_dirichlet Ω w v := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullP1Ritz_variational hd Ω hΩ _ _ _ _ w v

theorem simplicialRitz_integral_variational (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (w : H01 Ω) (v : simplicialFullP1 Ω R) :
    (∫ x in (Ω : Set (E d)), inner ℝ
      (H01_gradient Ω (simplicialRitz hd Ω hΩ R hfinite hspace w) x)
      (H01_gradient Ω (v : H01 Ω) x)) =
      ∫ x in (Ω : Set (E d)), inner ℝ (H01_gradient Ω w x) (H01_gradient Ω (v : H01 Ω) x) := by
  simpa only [← H01_dirichlet_eq_setIntegral] using
    simplicialRitz_variational hd Ω hΩ R hfinite hspace w v

theorem simplicialRitz_unique (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (w u : H01 Ω)
    (hu : u ∈ simplicialFullP1 Ω R)
    (hv : ∀ v : simplicialFullP1 Ω R, H01_dirichlet Ω u v = H01_dirichlet Ω w v) :
    u = simplicialRitz hd Ω hΩ R hfinite hspace w := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullP1Ritz_unique hd Ω hΩ _ _ _ _ w u hu hv

theorem existsUnique_simplicialRitz (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (w : H01 Ω) :
    ∃! r : H01 Ω, r ∈ simplicialFullP1 Ω R ∧
      ∀ v : simplicialFullP1 Ω R, H01_dirichlet Ω r v = H01_dirichlet Ω w v := by
  refine ⟨simplicialRitz hd Ω hΩ R hfinite hspace w,
    ⟨simplicialRitz_mem hd Ω hΩ R hfinite hspace w,
      simplicialRitz_variational hd Ω hΩ R hfinite hspace w⟩, ?_⟩
  rintro u ⟨hu, hv⟩
  exact simplicialRitz_unique hd Ω hΩ R hfinite hspace w u hu hv

theorem simplicialRitz_gradient_norm_le (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (w : H01 Ω) :
    ‖H01_gradient Ω (simplicialRitz hd Ω hΩ R hfinite hspace w)‖ ≤ ‖H01_gradient Ω w‖ := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact fullP1Ritz_gradient_norm_le hd Ω hΩ _ _ _ _ w

/-- The full zero-extended physical P1 space for an inner simplicial filling. -/
def innerSimplicialFullP1 (D Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω)
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) : Submodule ℝ (H01 Ω) :=
  (simplicialFullP1 D R).map (H01_inclusion h).toLinearMap

def innerSimplicialRitz (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (D : TopologicalSpace.Opens (E d))
    (h : D ≤ Ω) (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hfinite : R.faces.Finite) (hspace : R.space = closure (D : Set (E d))) :
    H01 Ω →L[ℝ] H01 Ω := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact innerAffineRitz hd Ω hΩ D h (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R)
    (simplicialTopCellHull_ae_cover D R hfinite hspace)

theorem innerSimplicialRitz_mem (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (D : TopologicalSpace.Opens (E d))
    (h : D ≤ Ω) (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hfinite : R.faces.Finite) (hspace : R.space = closure (D : Set (E d))) (w : H01 Ω) :
    innerSimplicialRitz hd Ω hΩ D h R hfinite hspace w ∈ innerSimplicialFullP1 D Ω h R := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact innerAffineRitz_mem hd Ω hΩ D h _ _ _ _ w

theorem innerSimplicialRitz_variational (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (D : TopologicalSpace.Opens (E d))
    (h : D ≤ Ω) (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hfinite : R.faces.Finite) (hspace : R.space = closure (D : Set (E d)))
    (w : H01 Ω) (v : innerSimplicialFullP1 D Ω h R) :
    H01_dirichlet Ω (innerSimplicialRitz hd Ω hΩ D h R hfinite hspace w) v =
      H01_dirichlet Ω w v := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact innerAffineRitz_variational hd Ω hΩ D h _ _ _ _ w v

theorem innerSimplicialRitz_existsUnique (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (D : TopologicalSpace.Opens (E d))
    (h : D ≤ Ω) (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hfinite : R.faces.Finite) (hspace : R.space = closure (D : Set (E d))) (w : H01 Ω) :
    ∃! r : H01 Ω, r ∈ innerSimplicialFullP1 D Ω h R ∧
      ∀ v : innerSimplicialFullP1 D Ω h R, H01_dirichlet Ω r v = H01_dirichlet Ω w v := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  exact existsUnique_innerAffineRitz hd Ω hΩ D h (simplicialTopCellHull R)
    (simplicialTopCellHull_measurableSet R) (simplicialTopCellHull_isBounded R)
    (simplicialTopCellHull_ae_cover D R hfinite hspace) w

end RitzMain.Analysis.Sobolev
