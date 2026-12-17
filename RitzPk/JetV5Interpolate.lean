import RitzPk.JetV5Trace
import RitzPk.HatV5Replace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import RitzMain.Realization.PhysicalMeshInterpolationError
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

open AffineInterpolation CornerV5
open scoped NNReal
variable {D : ℝ≥0} {f : V → ℝ} {κ : ℝ}

theorem interpolate (hc : Convex ℝ (Ω : Set V)) {L₀ : ℝ≥0} (hf : LipschitzWith L₀ f)
    (hz : ∀ x ∉ Ω, f x = 0) (u : H01 Ω) (hu : H01_value Ω u =ᵐ[volume] f)
    (hd : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hl : LipschitzOnWith D (fderiv ℝ f) Ω) (hk : M.ShapeBound κ) :
    ∃ I : F, (∀ s : T, ∀ x ∈ s.val, rep hΩ M I x = f x) ∧
      (∀ᵐ x ∂volume, |H01_value Ω (I.val-u) x| ≤ H^2*(D:ℝ)) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set V), ‖H01_gradient Ω (u-I.val) x‖ ≤ 3*κ*H*(D:ℝ)) := by
  obtain ⟨I,_,he,hn⟩ := nodal_space hΩ M f (fun x hx => hz x
    (fun h => hx.2 (Ω.isOpen.interior_eq.symm ▸ h)))
  have hcell (s : T) (x : V) (hx : x ∈ interior (cell s)) :
      |rep hΩ M I x - f x| ≤ H^2*(D:ℝ) ∧
      ‖gradient f x - gradient (rep hΩ M I) x‖ ≤ 3*κ*H*(D:ℝ) := by
    obtain ⟨hv,hg⟩ := local_jet M hc hf.continuous hd hl hk s (interior_subset hx) (M.interior_fit s hx)
    rw [he s (interior_subset hx),interior_grad M hΩ I s (he s) hx]
    have hle : diam (cell s) ≤ H := (M.maxDiameter_isGreatest ⟨x,M.interior_fit s hx⟩).2
      (mem_range_self _)
    have hk' : 0 ≤ κ := (div_nonneg diam_nonneg (hk s).1.le).trans (hk s).2
    refine ⟨hv.trans ?_,hg.trans ?_⟩
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ diam_nonneg hle 2) D.coe_nonneg
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) D.coe_nonneg
  have ha := ae_cells M (fun x => |rep hΩ M I x - f x| ≤ H^2*(D:ℝ) ∧
    ‖gradient f x - gradient (rep hΩ M I) x‖ ≤ 3*κ*H*(D:ℝ)) hcell
  refine ⟨I,hn,?_,?_⟩
  · rw [map_sub]
    filter_upwards [ha,hu,(rep_exists M I hΩ).choose_spec.2,
      Lp.coeFn_sub (H01_value Ω I.val) (H01_value Ω u),(H01_zero_outside Ω I.val.property).1]
      with x hx hux hix hs ho
    rw [hs,Pi.sub_apply,hux]
    by_cases h : x ∈ Ω
    · rw [hix]; exact (hx h).1
    have ho' : H01_value Ω I.val x = 0 := ho h
    rw [ho',hz x h,sub_zero,abs_zero]
    positivity
  rw [← ae_restrict_iff' Ω.isOpen.measurableSet] at ha
  rw [map_sub]
  filter_upwards [ha,ae_restrict_of_ae (lipschitz_gradient hΩ hf hz u hu),
    ae_restrict_of_ae (rep_grad hΩ M I),
    ae_restrict_of_ae (Lp.coeFn_sub (H01_gradient Ω u) (H01_gradient Ω I.val))]
    with x hx hux hix hs
  rw [hs,Pi.sub_apply,hux,hix]
  exact hx.2

end RitzPk.PlanarV5
