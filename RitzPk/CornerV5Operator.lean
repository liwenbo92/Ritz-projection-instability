import RitzPk.CornerV5Diagonal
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

def errorMap : BaireInput Ω →L[ℝ] Lp ℝ ∞ μ := by
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_of_lt (hΩ.measure_lt_top («μ» := volume)))
  let A := affineTrialStage Ω hΩ 1 M
  letI : FiniteDimensional ℝ (simplicialFullPk Ω 1 M.complex) := A.finite
  let T : BaireInput Ω →L[ℝ] Lp ℝ ∞ μ := (BoundedContinuousFunction.toLp ∞ μ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (H01 Ω) (BoundedContinuousFunction (E d) ℝ)).comp
      (continuousInputGraph Ω).subtypeL)
  let S : BaireInput Ω →L[ℝ] Lp ℝ ∞ μ :=
    (H01_finiteDimensionalLpTop Ω (simplicialFullPk Ω 1 M.complex) A.supFinite).comp
      (((meshRitz hd Ω hΩ 1 M).codRestrict (simplicialFullPk Ω 1 M.complex) (fun w => (meshRitz_variational hd Ω hΩ 1 M w).1)).comp (BaireInput.sobolevLinear Ω))
  exact {
    toFun := fun w => T w - S w
    map_add' := by intros; simp only [map_add]; abel
    map_smul' := by intros; simp only [map_smul,smul_sub,RingHom.id_apply]
    cont := T.continuous.sub S.continuous }

theorem errorMap_eq (w : BaireInput Ω) :
    ‖errorMap hd hΩ M w‖ =
    (physicalEssentialSup Ω (w.sobolev - meshRitz hd Ω hΩ 1 M w.sobolev)).toReal := by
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
  change ‖X-Y‖ = _
  rw [Lp.norm_def,physicalEssentialSup,map_sub]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  refine (Lp.coeFn_sub X Y).trans ?_
  exact (hx.sub hy).trans (ae_restrict_of_ae (Lp.coeFn_sub _ _).symm)

end RitzPk.CornerV5
