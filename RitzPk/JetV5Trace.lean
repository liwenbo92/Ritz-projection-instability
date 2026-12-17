import RitzPk.JetV5Cell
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

include hΩ in
theorem lipschitz_gradient {L₀ : ℝ≥0} (h : LipschitzWith L₀ f)
    (hz : ∀ x ∉ Ω, f x = 0) (u : H01 Ω) (hu : H01_value Ω u =ᵐ[volume] f) :
    H01_gradient Ω u =ᵐ[volume] gradient f := by
  have hc : HasCompactSupport f := hΩ.isCompact_closure.of_isClosed_subset
    isClosed_closure (closure_mono (fun x hx => by by_contra h; exact hx (hz x h)))
  obtain ⟨v,hv,hg⟩ := exists_H01_of_compactLipschitz h hc ⊤ (subset_univ _)
  have he : H01_inclusion (le_top : Ω ≤ ⊤) u = v :=
    H01_value_injective _ (Lp.ext (hu.trans hv.symm))
  rw [← he] at hg
  exact hg

theorem ae_cells (Q : V → Prop)
    (h : ∀ s : T, ∀ x ∈ interior (cell s), Q x) :
    ∀ᵐ x ∂volume, x ∈ (Ω : Set V) → Q x := by
  letI : Fintype T := (simplicialTopCells_finite _ M.finite_faces).fintype
  have hl (s : T) : ∀ᵐ x ∂volume, x ∈ cell s → Q x := by
    rw [← ae_restrict_iff' (simplicialTopCellHull_measurableSet _ s),
      convex_restrictVolume_eq_interior (cell s) (convex_convexHull ℝ _)]
    filter_upwards [ae_restrict_mem (μ:=volume) (isOpen_interior (s:=cell s)).measurableSet]
      with x hx
    exact h s x hx
  filter_upwards [ae_all_iff.mpr hl] with x hx hΩx
  obtain ⟨s,hs⟩ := mem_iUnion.mp (simplicialTopCellHull_cover Ω M.complex M.finite_faces
    M.carrier_eq hΩx)
  exact hx s hs

theorem interior_grad (I : F) (s : T)
    (he : EqOn (rep hΩ M I) (physicalCellNodalAffine M.complex f s) (cell s))
    {x : V} (hx : x ∈ interior (cell s)) :
    ‖gradient f x - gradient (rep hΩ M I) x‖ =
    ‖fderiv ℝ (physicalCellNodalAffine M.complex f s) x - fderiv ℝ f x‖ := by
  have hl : rep hΩ M I =ᶠ[𝓝 x] (physicalCellNodalAffine M.complex f s : V → ℝ) :=
    (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hx)).mono fun _ h => he h
  unfold gradient
  rw [hl.fderiv_eq,← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]

end RitzPk.PlanarV5
