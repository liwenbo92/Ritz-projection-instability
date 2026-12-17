import RitzPk.LocalInverseTransfer
import RitzPk.LocalInverseUniform
import RitzMain.Analysis.BarycentricStiffness

/-! The local inverse estimate for genuine mapped total-degree spaces.
The reference simplex and normalized inverse bound are fixed before the
domain, mesh, cell, individual bi-Lipschitz bound and trial function. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk

open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Completion

variable {d k : ℕ}

/-- The constant depends only on the dimension, degree, reference simplex and
normalized inverse derivative bound. No face hypotheses are imposed. -/
theorem localInverse (hd : 2 ≤ d) (_hk : 1 ≤ k)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (L : ℝ) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : TopologicalSpace.Opens (E d)) (M : MappedMesh Ω) (i : Fin M.n),
      (M.T i).refCell = affineBasisHull q →
      (∃ B : ℝ, ClosedCellBiLipschitz (M.T i) B) →
      (∀ᵐ x ∂volume.restrict (M.T i).cell,
        diam (M.T i).cell * ‖fderiv ℝ (M.T i).inverse x‖ ≤ L) →
      ∀ v : H01 Ω, v ∈ (M.pkStage k).V → ∀ᵐ x ∂volume.restrict (M.T i).cell,
        (H01_value Ω v x) ^ 2 * diam (M.T i).cell ^ d ≤
          c * ∫ y in (M.T i).cell, (H01_value Ω v y) ^ 2 := by
  -- The local argument even includes degree zero.
  obtain ⟨C, hC, href⟩ := LocalInverse.compact_estimate k (affineBasisHull q)
    (affineBasisHull q) (affineBasisHull_isCompact q) (affineBasisHull_isCompact q)
    (affineBasisHull_interior_nonempty q)
  obtain ⟨c, hc, hstage⟩ := LocalInverse.stage_estimate hd k L C hL hC
  refine ⟨c, hc, ?_⟩
  intro Ω M i hq
  apply hstage Ω M i
  rw [hq]
  exact href

/-- The same bound for variable reference simplices with uniform inradius
and diameter bounds. The inradius is the supremum of true closed-ball radii. -/
theorem localInverseUniform (hd : 2 ≤ d) (_hk : 1 ≤ k)
    (r R L : ℝ) (hr : 0 < r) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : TopologicalSpace.Opens (E d)) (M : MappedMesh Ω) (i : Fin M.n),
      r ≤ physicalInradius (M.T i).refCell → diam (M.T i).refCell ≤ R →
      (∃ B : ℝ, ClosedCellBiLipschitz (M.T i) B) →
      (∀ᵐ x ∂volume.restrict (M.T i).cell,
        diam (M.T i).cell * ‖fderiv ℝ (M.T i).inverse x‖ ≤ L) →
      ∀ v : H01 Ω, v ∈ (M.pkStage k).V → ∀ᵐ x ∂volume.restrict (M.T i).cell,
        (H01_value Ω v x) ^ 2 * diam (M.T i).cell ^ d ≤
          c * ∫ y in (M.T i).cell, (H01_value Ω v y) ^ 2 := by
  obtain ⟨C, hC, href⟩ := LocalInverse.uniform_estimate (d := d) (by omega) k r R hr
  obtain ⟨c, hc, hstage⟩ := LocalInverse.stage_estimate hd k L C hL hC
  refine ⟨c, hc, ?_⟩
  intro Ω M i hin hout
  have hne : (M.T i).refCell.Nonempty := by
    obtain ⟨x, hx⟩ := M.interiorsNonempty i
    exact ⟨(M.T i).inverse x, (M.T i).mapsInverse (interior_subset hx)⟩
  exact hstage Ω M i (href _ (Geometry.Host.chart_ref_compact (M.T i)) hne hin hout)

end RitzPk
