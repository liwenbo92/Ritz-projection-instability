import RitzPk.CornerV5Fixed
import RitzPk.Completion.Inputs.BaireOperators
import RitzMain.Realization.H01FiniteDimensionalEssentialSup
import RitzPk.Completion.Public.ExactAffineExplicit
import RitzPk.Completion.Geometry.HostCanonicalRepresentatives
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Completion
open scoped Classical ENNReal Distributions
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d))) (M : BoundaryFittedMesh Ω)

open Completion.Inputs
open scoped Topology
local notation "μ" => volume.restrict (Ω : Set (E d))

theorem error_finite (w : BaireInput Ω) :
    physicalEssentialSup Ω (w.sobolev - meshRitz hd Ω hΩ 1 M w.sobolev) ≠ ⊤ := by
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_of_lt (hΩ.measure_lt_top («μ» := volume)))
  let A := affineTrialStage Ω hΩ 1 M
  letI : FiniteDimensional ℝ (simplicialFullPk Ω 1 M.complex) := A.finite
  let v : simplicialFullPk Ω 1 M.complex := ⟨A.ritz hd w.sobolev,A.ritz_mem hd _⟩
  let X := BoundedContinuousFunction.toLp ∞ μ ℝ w.representative
  let Y := H01_finiteDimensionalLpTop Ω (simplicialFullPk Ω 1 M.complex) A.supFinite v
  have hx : (X : E d → ℝ) =ᵐ[μ] H01_value Ω w.sobolev :=
    (BoundedContinuousFunction.coeFn_toLp ∞ μ ℝ w.representative).trans
      (ae_restrict_of_ae w.represents.symm)
  have hy : (Y : E d → ℝ) =ᵐ[μ] H01_value Ω (meshRitz hd Ω hΩ 1 M w.sobolev) :=
    H01_finiteDimensionalLpTop_ae Ω (simplicialFullPk Ω 1 M.complex) A.supFinite v
  have he : eLpNorm (X-Y : Lp ℝ ∞ μ) ∞ μ =
      physicalEssentialSup Ω (w.sobolev - meshRitz hd Ω hΩ 1 M w.sobolev) := by
    rw [physicalEssentialSup,map_sub]
    apply eLpNorm_congr_ae
    refine (Lp.coeFn_sub X Y).trans ?_
    exact (hx.sub hy).trans (ae_restrict_of_ae (Lp.coeFn_sub _ _).symm)
  rw [← he]
  exact (Lp.memLp (X-Y)).2.ne

end RitzPk.CornerV5
