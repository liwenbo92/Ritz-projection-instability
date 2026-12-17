import RitzMain.Geometry.CubeGridCoverage
import RitzMain.Geometry.ReferenceSimplexBounds
import RitzMain.Geometry.ReferenceSimplexInradius
import RitzMain.Geometry.PhysicalSimplexShape

/-!
Uniform bounds for the actual permutation-indexed grid reference family. The
family is constructed by chainBasis; it is not a geometric input oracle. All
constants precede the resolution, grid index and permutation. Physical image
bounds use an actual affine equivalence with stated uniform operator bounds.
-/

set_option autoImplicit false
open Set Metric
open scoped BigOperators

namespace RitzMain.Geometry.OrderedRefinement
open AffineInterpolation
noncomputable section

theorem exists_grid_reference_bounds (d : ℕ) :
    ∃ D C r : ℝ, 0 < D ∧ 0 < C ∧ 0 < r ∧
      ∀ (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)),
        let b := gridCellBasis n hn v σ
        (n : ℝ)⁻¹ * (∑ i, ‖coordDerivative b i‖) ≤ C ∧
        (∀ i j, ‖b i - b j‖ ≤ D * (n : ℝ)⁻¹) ∧
        (∀ x ∈ convexHull ℝ (range b), ∀ i, ‖b i - x‖ ≤ D * (n : ℝ)⁻¹) ∧
        let c := gridOrigin v + (n : ℝ)⁻¹ • referenceCenter (chainBasis σ)
        c ∈ convexHull ℝ (range b) ∧
        closedBall c ((n : ℝ)⁻¹ * r) ⊆ convexHull ℝ (range b) := by
  obtain ⟨D, hD, C, hC, hbound⟩ := exists_finite_reference_interpolation_bounds
    (fun σ : Equiv.Perm (Fin d) => chainBasis σ)
  obtain ⟨r, hr, hball⟩ := exists_finite_reference_inscribed_ball
    (fun σ : Equiv.Perm (Fin d) => chainBasis σ)
  refine ⟨D, C, r, hD, hC, hr, ?_⟩
  intro n hn v σ
  have hsize := hbound σ (gridOrigin v) (n : ℝ)⁻¹ (gridScale_pos n hn)
  have hballs := hball σ (gridOrigin v) (n : ℝ)⁻¹ (gridScale_pos n hn)
  exact ⟨hsize.1, hsize.2.1, hsize.2.2, hballs.1, hballs.2⟩

theorem exists_grid_physical_shape_bounds (d : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ a₀ b₀ κ₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧ 0 < κ₀ ∧
      ∀ (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
        (T : (Fin d → ℝ) ≃L[ℝ] F) (w : F),
        (∀ z, m * ‖z‖ ≤ ‖T z‖) → (∀ z, ‖T z‖ ≤ M * ‖z‖) →
        let P := convexHull ℝ (range (affineImageBasis (gridCellBasis n hn v σ) T w))
        P.Nonempty ∧ Bornology.IsBounded P ∧ a₀ * (n : ℝ)⁻¹ ≤ Metric.diam P ∧
          Metric.diam P ≤ b₀ * (n : ℝ)⁻¹ ∧ 0 < physicalInradius P ∧
          Metric.diam P / physicalInradius P ≤ κ₀ := by
  obtain ⟨a₀, b₀, κ₀, ha₀, hb₀, hκ₀, hbound⟩ :=
    exists_finite_reference_affine_shape_constants (F := F)
      (fun σ : Equiv.Perm (Fin d) => chainBasis σ) hm hM
  refine ⟨a₀, b₀, κ₀, ha₀, hb₀, hκ₀, ?_⟩
  intro n hn v σ T w hlower hupper
  exact hbound σ (gridOrigin v) (n : ℝ)⁻¹ (gridScale_pos n hn) T w hlower hupper

end
end RitzMain.Geometry.OrderedRefinement
