import RitzMain.Analysis.AffineCellGradient
import RitzMain.Analysis.SimplicialAffineP1
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- Genuine L2 gradients have an integrable physical inner product on every
set, without a finite-volume or geometric assumption. -/
theorem gradientL2_inner_integrableOn (G H : GradientL2 d) (S : Set (E d)) :
    IntegrableOn (fun x => inner ℝ (G x) (H x)) S volume :=
  (L2.integrable_inner (𝕜 := ℝ) G H).integrableOn

/-- Convex-frontier nullness transfers the actual local gradient theorem
from the ordinary interior back to the whole physical cell. -/
theorem weakGradient_eq_affineRieszGradient_ae_on_convex (q : GraphL2 d)
    (hq : HasWeakGradientL2 q) (S : Set (E d)) (hS : Convex ℝ S)
    (a : E d →ᵃ[ℝ] ℝ) (hvalue : q.1 =ᵐ[volume.restrict S] a) :
    q.2 =ᵐ[volume.restrict S] (fun _ => affineRieszGradient a) := by
  rw [convex_restrictVolume_eq_interior S hS] at hvalue ⊢
  exact weakGradient_eq_affineRieszGradient_ae_on q hq isOpen_interior a hvalue

/-- Actual finite volume, both actual integrability guards, and the literal
element energy. No cell-gradient or energy identity is supplied as an input. -/
theorem weakGradient_affine_cell_energy_with_guards (q r : GraphL2 d)
    (hq : HasWeakGradientL2 q) (hr : HasWeakGradientL2 r)
    (S : Set (E d)) (hS : Convex ℝ S) (hbounded : Bornology.IsBounded S)
    (a b : E d →ᵃ[ℝ] ℝ)
    (ha : q.1 =ᵐ[volume.restrict S] a) (hb : r.1 =ᵐ[volume.restrict S] b) :
    volume S ≠ ∞ ∧
      IntegrableOn (fun x => inner ℝ (q.2 x) (r.2 x)) S volume ∧
      IntegrableOn (fun _x => inner ℝ (affineRieszGradient a) (affineRieszGradient b))
        S volume ∧
      (∫ x in S, inner ℝ (q.2 x) (r.2 x)) =
        volume.real S * inner ℝ (affineRieszGradient a) (affineRieszGradient b) := by
  have hfinite : volume S ≠ ∞ := hbounded.measure_lt_top.ne
  have hga := weakGradient_eq_affineRieszGradient_ae_on_convex q hq S hS a ha
  have hgb := weakGradient_eq_affineRieszGradient_ae_on_convex r hr S hS b hb
  refine ⟨hfinite, gradientL2_inner_integrableOn q.2 r.2 S, integrableOn_const hfinite, ?_⟩
  calc
    (∫ x in S, inner ℝ (q.2 x) (r.2 x)) =
        ∫ _x in S, inner ℝ (affineRieszGradient a) (affineRieszGradient b) := by
      apply integral_congr_ae
      filter_upwards [hga, hgb] with x hx hy
      rw [hx, hy]
    _ = volume.real S * inner ℝ (affineRieszGradient a) (affineRieszGradient b) := by
      simp only [setIntegral_const, smul_eq_mul]

theorem weakGradient_affine_cell_energy (q r : GraphL2 d)
    (hq : HasWeakGradientL2 q) (hr : HasWeakGradientL2 r)
    (S : Set (E d)) (hS : Convex ℝ S) (hbounded : Bornology.IsBounded S)
    (a b : E d →ᵃ[ℝ] ℝ)
    (ha : q.1 =ᵐ[volume.restrict S] a) (hb : r.1 =ᵐ[volume.restrict S] b) :
    (∫ x in S, inner ℝ (q.2 x) (r.2 x)) =
      volume.real S * inner ℝ (affineRieszGradient a) (affineRieszGradient b) :=
  (weakGradient_affine_cell_energy_with_guards q r hq hr S hS hbounded a b ha hb).2.2.2

theorem H01_gradient_eq_affineRieszGradient_ae_on_convex
    (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    (S : Set (E d)) (hS : Convex ℝ S) (a : E d →ᵃ[ℝ] ℝ)
    (ha : H01_value Ω u =ᵐ[volume.restrict S] a) :
    H01_gradient Ω u =ᵐ[volume.restrict S] (fun _ => affineRieszGradient a) :=
  weakGradient_eq_affineRieszGradient_ae_on_convex u.val
    (H01_hasWeakGradientL2 Ω u.property) S hS a ha

theorem H01_affine_cell_energy_with_guards
    (Ω : TopologicalSpace.Opens (E d)) (u v : H01 Ω)
    (S : Set (E d)) (hS : Convex ℝ S) (hbounded : Bornology.IsBounded S)
    (a b : E d →ᵃ[ℝ] ℝ)
    (ha : H01_value Ω u =ᵐ[volume.restrict S] a)
    (hb : H01_value Ω v =ᵐ[volume.restrict S] b) :
    volume S ≠ ∞ ∧
      IntegrableOn (fun x => inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) S volume ∧
      IntegrableOn (fun _x => inner ℝ (affineRieszGradient a) (affineRieszGradient b))
        S volume ∧
      (∫ x in S, inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) =
        volume.real S * inner ℝ (affineRieszGradient a) (affineRieszGradient b) :=
  weakGradient_affine_cell_energy_with_guards u.val v.val
    (H01_hasWeakGradientL2 Ω u.property) (H01_hasWeakGradientL2 Ω v.property)
    S hS hbounded a b ha hb

/-- The requested literal element-energy identity in the genuine H01 space. -/
theorem H01_affine_cell_energy (Ω : TopologicalSpace.Opens (E d)) (u v : H01 Ω)
    (S : Set (E d)) (hS : Convex ℝ S) (hbounded : Bornology.IsBounded S)
    (a b : E d →ᵃ[ℝ] ℝ)
    (ha : H01_value Ω u =ᵐ[volume.restrict S] a)
    (hb : H01_value Ω v =ᵐ[volume.restrict S] b) :
    (∫ x in S, inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) =
      volume.real S * inner ℝ (affineRieszGradient a) (affineRieszGradient b) :=
  (H01_affine_cell_energy_with_guards Ω u v S hS hbounded a b ha hb).2.2.2

/-- All finite physical vertex hulls supply the convexity and boundedness
guards, including empty or lower-dimensional hulls. -/
theorem H01_affine_finsetHull_energy (Ω : TopologicalSpace.Opens (E d)) (u v : H01 Ω)
    (V : Finset (E d)) (a b : E d →ᵃ[ℝ] ℝ)
    (ha : H01_value Ω u =ᵐ[volume.restrict (convexHull ℝ (V : Set (E d)))] a)
    (hb : H01_value Ω v =ᵐ[volume.restrict (convexHull ℝ (V : Set (E d)))] b) :
    (∫ x in convexHull ℝ (V : Set (E d)),
        inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) =
      volume.real (convexHull ℝ (V : Set (E d))) *
        inner ℝ (affineRieszGradient a) (affineRieszGradient b) :=
  H01_affine_cell_energy Ω u v _ (convex_convexHull ℝ _)
    (V.finite_toSet.isCompact_convexHull ℝ).isBounded a b ha hb

/-- A literal finite physical simplex, in any admissible dimension, needs
no caller-supplied volume, boundedness, or gradient-identification witness. -/
theorem H01_affine_simplex_energy (Ω : TopologicalSpace.Opens (E d)) (u v : H01 Ω)
    {k : ℕ} (s : Affine.Simplex ℝ (E d) k) (a b : E d →ᵃ[ℝ] ℝ)
    (ha : H01_value Ω u =ᵐ[volume.restrict (convexHull ℝ (range s.points))] a)
    (hb : H01_value Ω v =ᵐ[volume.restrict (convexHull ℝ (range s.points))] b) :
    (∫ x in convexHull ℝ (range s.points),
        inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) =
      volume.real (convexHull ℝ (range s.points)) *
        inner ℝ (affineRieszGradient a) (affineRieszGradient b) :=
  H01_affine_cell_energy Ω u v _ (convex_convexHull ℝ _)
    ((finite_range s.points).isCompact_convexHull ℝ).isBounded a b ha hb

/-- FULL simplicial P1 membership supplies actual affine witnesses on each
physical top cell; their actual weak gradients and physical energy follow. -/
theorem simplicialFullP1_cell_energy (Ω : TopologicalSpace.Opens (E d))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (u v : H01 Ω)
    (hu : u ∈ simplicialFullP1 Ω R) (hv : v ∈ simplicialFullP1 Ω R)
    (s : simplicialTopCells R) :
    ∃ a b : E d →ᵃ[ℝ] ℝ,
      H01_value Ω u =ᵐ[volume.restrict (simplicialTopCellHull R s)] a ∧
      H01_value Ω v =ᵐ[volume.restrict (simplicialTopCellHull R s)] b ∧
      H01_gradient Ω u =ᵐ[volume.restrict (simplicialTopCellHull R s)]
        (fun _ => affineRieszGradient a) ∧
      H01_gradient Ω v =ᵐ[volume.restrict (simplicialTopCellHull R s)]
        (fun _ => affineRieszGradient b) ∧
      volume (simplicialTopCellHull R s) ≠ ∞ ∧
      IntegrableOn (fun x => inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x))
        (simplicialTopCellHull R s) volume ∧
      (∫ x in simplicialTopCellHull R s,
          inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) =
        volume.real (simplicialTopCellHull R s) *
          inner ℝ (affineRieszGradient a) (affineRieszGradient b) := by
  obtain ⟨a, ha⟩ := (mem_simplicialFullP1_iff Ω R u).mp hu s.val s.property.1 s.property.2
  obtain ⟨b, hb⟩ := (mem_simplicialFullP1_iff Ω R v).mp hv s.val s.property.1 s.property.2
  have hconvex : Convex ℝ (simplicialTopCellHull R s) := convex_convexHull ℝ _
  have hga := H01_gradient_eq_affineRieszGradient_ae_on_convex Ω u _ hconvex a ha
  have hgb := H01_gradient_eq_affineRieszGradient_ae_on_convex Ω v _ hconvex b hb
  have henergy := H01_affine_cell_energy_with_guards Ω u v _ hconvex
    (simplicialTopCellHull_isBounded R s) a b ha hb
  exact ⟨a, b, ha, hb, hga, hgb, henergy.1, henergy.2.1, henergy.2.2.2⟩

end RitzMain.Analysis.Sobolev
