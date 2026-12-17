import RitzPk.LocalInverseJacobian

/-! Transfer of a common reference polynomial estimate. The literal pullback
has a pointwise bound, and Sobolev representatives have an almost-everywhere
bound. No choice of traces on cell interfaces is involved. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalInverse

open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open Completion

variable {d k : ℕ}

def ReferenceBound (k : ℕ) (C : ℝ) (S : Set (E d)) : Prop :=
  ∀ (b : Coefficients d k) (y : E d), y ∈ S →
    (evalPolynomial b y) ^ 2 ≤ C * ∫ z in S, (evalPolynomial b z) ^ 2

theorem physical_estimate (hd : 2 ≤ d) (k : ℕ) (L C : ℝ) (hL : 0 < L) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : MappedCell d, Convex ℝ T.refCell →
      ReferenceBound k C T.refCell →
      (∃ B : ℝ, ClosedCellBiLipschitz T B) →
      (∀ᵐ x ∂volume.restrict T.cell, diam T.cell * ‖fderiv ℝ T.inverse x‖ ≤ L) →
      ∀ (b : Coefficients d k) (x : E d), x ∈ T.cell →
        (T.physicalPolynomial b x) ^ 2 * diam T.cell ^ d ≤
          c * ∫ y in T.cell, (T.physicalPolynomial b y) ^ 2 := by
  obtain ⟨K, hK, hcomp⟩ := integral_comparison hd L hL
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro T hc href hB hD b x hx
  have hb := href b (T.inverse x) (T.mapsInverse hx)
  have hi := hcomp T hc hB hD (fun y => (evalPolynomial b y) ^ 2) (fun _ => sq_nonneg _)
    (T.physicalPolynomial_memLp b).integrable_sq
  calc
    _ ≤ (C * ∫ y in T.refCell, (evalPolynomial b y) ^ 2) * diam T.cell ^ d :=
      mul_le_mul_of_nonneg_right hb (pow_nonneg diam_nonneg d)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc C K]
      exact mul_le_mul_of_nonneg_left hi hC.le

theorem stage_estimate (hd : 2 ≤ d) (k : ℕ) (L C : ℝ) (hL : 0 < L) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : TopologicalSpace.Opens (E d)) (M : MappedMesh Ω) (i : Fin M.n),
      ReferenceBound k C (M.T i).refCell →
      (∃ B : ℝ, ClosedCellBiLipschitz (M.T i) B) →
      (∀ᵐ x ∂volume.restrict (M.T i).cell,
        diam (M.T i).cell * ‖fderiv ℝ (M.T i).inverse x‖ ≤ L) →
      ∀ v : H01 Ω, v ∈ (M.pkStage k).V → ∀ᵐ x ∂volume.restrict (M.T i).cell,
        (H01_value Ω v x) ^ 2 * diam (M.T i).cell ^ d ≤
          c * ∫ y in (M.T i).cell, (H01_value Ω v y) ^ 2 := by
  obtain ⟨c, hc, hcell⟩ := physical_estimate hd k L C hL hC
  refine ⟨c, hc, ?_⟩
  intro Ω M i href hB hD v hv
  have hconvex : Convex ℝ (M.T i).refCell := by
    rw [M.refSimplex i]
    exact convex_convexHull ℝ _
  obtain ⟨b, hb⟩ := (mem_fullMappedP_iff Ω (fun _ => k) M.T v).mp hv i
  have hi : (∫ y in (M.T i).cell, (H01_value Ω v y) ^ 2) =
      ∫ y in (M.T i).cell, ((M.T i).physicalPolynomial b y) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hb] with y hy
    rw [hy]
  filter_upwards [hb, ae_restrict_mem (M.T i).compactCell.measurableSet] with x he hx
  rw [he, hi]
  exact hcell (M.T i) hconvex href hB hD b x hx

end RitzPk.LocalInverse
