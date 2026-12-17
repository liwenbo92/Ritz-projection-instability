import RitzPk.MomentV5Identity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {Ω : TopologicalSpace.Opens V}
open LocalEnergy Completion
variable (M : BoundaryFittedMesh Ω) (hΩ : Bornology.IsBounded (Ω : Set V))
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)

theorem weighted_error (z : V) (G : H01 Ω) :
    let e := G - R G
    ∃ v : H01 Ω, H01_value Ω v =ᵐ[volume] (fun x => ‖x-z‖^2 * H01_value Ω e x) ∧
      H01_gradient Ω v =ᵐ[volume] (fun x => ‖x-z‖^2 • H01_gradient Ω e x +
        H01_value Ω e x • ((2:ℝ) • (x-z))) ∧
      ∀ I : F, moment e z = 2*‖H01_value Ω e‖^2 + H01_dirichlet Ω e (v-I.val) := by
  let e := G - R G
  obtain ⟨v,hv,hg,he⟩ := square_weight hΩ z e
  refine ⟨v,hv,hg,fun I => ?_⟩
  have ho : H01_dirichlet Ω e I.val = 0 := CornerV5.orthogonal (by decide) hΩ M G I
  change moment e z = _ + H01_dirichlet Ω e (v-I.val)
  rw [he]
  unfold H01_dirichlet at *
  rw [map_sub (H01_gradient Ω) v,inner_sub_right,ho,sub_zero]

end RitzPk.PlanarV5
