import RitzPk.Completion.Core.InverseNeighborJacobian
import RitzPk.Completion.Geometry.IntrinsicOpenImage

/-! The inverse change of variables on one closed cell. Individual chart
bounds are used only for null sets and for the change of variables. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalInverse

open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open Completion

variable {d : ℕ}

theorem cell_frontier_null (hd : 2 ≤ d) (T : MappedCell d) {B : ℝ}
    (hB : ClosedCellBiLipschitz T B) (hc : Convex ℝ T.refCell) :
    volume (frontier T.cell) = 0 := by
  have hLip : LipschitzOnWith ⟨B, hB.1.le⟩ T.forward T.refCell :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => (hB.2 x hx y hy).2)
  have hclosed := (Geometry.Host.chart_ref_compact T).isClosed.closure_eq
  have hsub : frontier T.refCell ⊆ T.refCell := frontier_subset_closure.trans_eq hclosed
  have hb : frontier T.cell ⊆ T.forward '' frontier T.refCell := by
    intro x hx
    rw [frontier, T.compactCell.isClosed.closure_eq] at hx
    refine ⟨T.inverse x, ?_, T.rightInverse hx.1⟩
    rw [frontier, hclosed]
    refine ⟨T.mapsInverse hx.1, fun hi => hx.2 ?_⟩
    simpa only [T.rightInverse hx.1] using
      Geometry.Intrinsic.maps_reference_interior hd T hB hc hi
  exact measure_mono_null hb
    (Geometry.Host.chart_image_null T hLip hsub (hc.addHaar_frontier volume))

theorem ae_cell_interior (hd : 2 ≤ d) (T : MappedCell d) {B : ℝ}
    (hB : ClosedCellBiLipschitz T B) (hc : Convex ℝ T.refCell) :
    ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell := by
  apply (ae_restrict_iff' T.compactCell.measurableSet).mpr
  filter_upwards [interior_ae_eq_of_null_frontier (cell_frontier_null hd T hB hc)]
    with x hx hcell
  exact Eq.mpr hx hcell

/-- No division by the diameter is required. -/
theorem scaled_det (d : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : ℝ), 0 ≤ h → ∀ A : E d →L[ℝ] E d,
      h * ‖A‖ ≤ L → h ^ d * |A.det| ≤ K := by
  obtain ⟨J, hJ, hj⟩ := InverseNeighbor.exists_operatorDet_scaled_bound d
  refine ⟨J * L ^ d, by positivity, ?_⟩
  intro h hh A hA
  have hb : ‖h • A‖ ≤ L := by
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  have he : (h • A).det = h ^ d * A.det := by
    change (h • A.toLinearMap).det = _
    rw [LinearMap.det_smul, finrank_euclideanSpace_fin]
  have hdet := hj L hL (h • A) hb
  rwa [he, abs_mul, abs_of_nonneg (pow_nonneg hh d)] at hdet

/-- A single inverse-only constant controls nonnegative integrals on every
convex reference cell. The inverse is the actual specified chart. -/
theorem integral_comparison (hd : 2 ≤ d) (L : ℝ) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : MappedCell d, Convex ℝ T.refCell →
      (∃ B : ℝ, ClosedCellBiLipschitz T B) →
      (∀ᵐ x ∂volume.restrict T.cell, diam T.cell * ‖fderiv ℝ T.inverse x‖ ≤ L) →
      ∀ g : E d → ℝ, (∀ y, 0 ≤ g y) → IntegrableOn (g ∘ T.inverse) T.cell →
      (∫ y in T.refCell, g y) * diam T.cell ^ d ≤
        K * ∫ x in T.cell, g (T.inverse x) := by
  obtain ⟨K, hK, hdet⟩ := scaled_det d L hL
  refine ⟨K, hK, ?_⟩
  rintro T hc ⟨B, hB⟩ hD g hg hgi
  rw [InverseNeighbor.inverse_integral_closedCell T hB (ae_cell_interior hd T hB hc) g,
    ← integral_mul_const, ← integral_const_mul]
  apply integral_mono_of_nonneg _ (hgi.integrable.const_mul K)
  · filter_upwards [hD] with x hx
    dsimp only [Function.comp_apply]
    rw [smul_eq_mul, mul_comm _ (diam T.cell ^ d), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdet _ diam_nonneg _ hx) (hg _)
  · filter_upwards with x
    rw [Pi.zero_apply, smul_eq_mul]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (hg _)) (pow_nonneg diam_nonneg d)

end RitzPk.LocalInverse
