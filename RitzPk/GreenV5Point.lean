import RitzPk.HatV5Trace
import RitzPk.GreenV5Energy
import RitzPk.LocalLog
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {K : Set V}

variable {Ω : TopologicalSpace.Opens V} (M : BoundaryFittedMesh Ω)
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex

open LocalEnergy Completion InnerProductSpace

variable (hΩ : Bornology.IsBounded (Ω : Set V))
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "a" => H01_dirichlet Ω

def projected (u : H01 Ω) : F :=
  ⟨R u,(meshRitz_variational (by decide) Ω hΩ 1 M u).1⟩

theorem point_identity (s : T) {z : V} (hz : z ∈ cell s) (δ : P) (G : H01 Ω)
    (hδ : ∀ p : P, (∫ x in cell s, δ x * p x) = p z)
    (hg : ∀ w : H01 Ω, a G w = ∫ x in cell s, δ x * H01_value Ω w x)
    (u : H01 Ω) (I : F) :
    CornerV5.rep hΩ M I z - CornerV5.rep hΩ M (projected M hΩ u) z =
      (∫ x in cell s, δ x * H01_value Ω (I.val-u) x) + a (G-R G) (u-I.val) := by
  have h (w : F) : a G w.val = CornerV5.rep hΩ M w z := by
    obtain ⟨p,hp⟩ := CornerV5.cell_affine hΩ M w s
    have hv := (CornerV5.rep_exists M w hΩ).choose_spec.2
    rw [hg,hp hz,← hδ p]
    apply integral_congr_ae
    filter_upwards [hv.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ:=volume) (simplicialTopCellHull_measurableSet M.complex s)] with x hx hy
    change H01_value Ω w.val x = CornerV5.rep hΩ M w x at hx
    rw [hx,hp hy]
  rw [← h I,← h (projected M hΩ u),← hg,← CornerV5.recover (by decide) hΩ M u G I]
  change a G I.val - a G (R u) = _
  unfold H01_dirichlet
  rw [map_sub,map_sub,inner_sub_right,inner_sub_right]
  ring

end RitzPk.PlanarV5
