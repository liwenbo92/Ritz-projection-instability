import RitzPk.GreenV5Estimate
import RitzPk.V05AreaLog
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

local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)

theorem rate_of_green (hne : (Ω : Set V).Nonempty) {κ : ℝ} (hk : M.ShapeBound κ)
    (u : H01 Ω) (I : F) {A B J D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hi : ∀ᵐ x ∂volume, |H01_value Ω (I.val-u) x| ≤ A*H^2*D)
    (hg : ∀ᵐ x ∂volume.restrict (Ω : Set V), ‖H01_gradient Ω (u-I.val) x‖ ≤ B*H*D)
    (hl : L1Green M hΩ (J*H*L)) :
    physicalEssentialSup Ω (u-R u) ≤ ENNReal.ofReal ((65*A+J*B)*H^2*L*D) := by
  have hh : 0 ≤ H := Real.sSup_nonneg (by rintro _ ⟨s,rfl⟩; exact diam_nonneg)
  apply (estimated_error M hΩ hne hk u I (A:=A*H^2*D) (B:=B*H*D) (by positivity) (by positivity) hi hg hl).trans
  apply ENNReal.ofReal_le_ofReal
  linarith only [show 0 ≤ 65*A*H^2*|Real.log M.minDiameter| *D by positivity]

theorem rate_area (hne : (Ω : Set V).Nonempty)
    (w : H01 Ω) {C D c α : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 ≤ D)
    (harea : ∀ s : T, c*H^α ≤ volume.real (cell s))
    (hr : physicalEssentialSup Ω w ≤ ENNReal.ofReal (C*H^2*L*D)) :
    physicalEssentialSup Ω w ≤
      ENNReal.ofReal (C*areaConstant c α*H^2*(1+|Real.log H|)*D) := by
  apply hr.trans
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (area_log M hc hne harea)
    (by positivity : 0 ≤ C*H^2)) hd).trans_eq (by ring)

end RitzPk.PlanarV5
