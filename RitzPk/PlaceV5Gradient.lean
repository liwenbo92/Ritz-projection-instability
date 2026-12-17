import RitzPk.PlaceV5Mesh
import Mathlib.Tactic
import RitzMain.Realization.PhysicalNodalGluing
import RitzMain.Analysis.AffineCellEnergy
import RitzPk.CornerV5Bellman
import RitzPk.CornerV5Trial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
variable (M : BoundaryFittedMesh Ω)
local notation "T" => simplicialTopCells M.complex
local notation "K" => simplicialTopCellHull M.complex

def grad (v : E d → ℝ) := gradient (physicalNodalInterpolant M.complex v)

theorem grad_on (v : E d → ℝ) (s : T) :
    grad M v =ᵐ[volume.restrict (K s)]
      (fun _ => affineRieszGradient (physicalCellNodalAffine M.complex v s)) := by
  rw [convex_restrictVolume_eq_interior (K s) (convex_convexHull ℝ _)]
  filter_upwards [ae_restrict_mem (μ:=volume) (isOpen_interior (s:=K s)).measurableSet] with x hx
  have he : physicalNodalInterpolant M.complex v =ᶠ[𝓝 x] physicalCellNodalAffine M.complex v s :=
    Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)
      (physicalNodalInterpolant_on_cell M.complex v s)
  rw [← affine_gradient_eq_riesz _ x]
  unfold grad gradient
  rw [he.fderiv_eq]

theorem on_cells {P : E d → Prop}
    (h : ∀ s : T, ∀ᵐ x ∂volume.restrict (K s), P x) :
    ∀ᵐ x ∂volume.restrict Ω, P x := by
  letI : Fintype T := (simplicialTopCells_finite _ M.finite_faces).fintype
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
  have he : ∀ s : T, ∀ᵐ x ∂volume, x ∈ K s → P x :=
    fun s => (ae_restrict_iff' (simplicialTopCellHull_measurableSet _ s)).mp (h s)
  filter_upwards [ae_all_iff.mpr he] with x hx hΩ
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp
    (simplicialTopCellHull_cover Ω _ M.finite_faces M.carrier_eq hΩ)
  exact hx s hs

theorem integrable_pair (u v : E d → ℝ) :
    IntegrableOn (fun x => ⟪grad M u x,grad M v x⟫) Ω := by
  letI : Fintype T := (simplicialTopCells_finite _ M.finite_faces).fintype
  apply IntegrableOn.mono_set _ (simplicialTopCellHull_cover Ω _ M.finite_faces M.carrier_eq)
  rw [integrableOn_finite_iUnion]
  intro s
  have h := integrableOn_const (μ:=volume) (s:=K s)
    (C:=⟪affineRieszGradient (physicalCellNodalAffine M.complex u s),
      affineRieszGradient (physicalCellNodalAffine M.complex v s)⟫)
    (simplicialTopCellHull_isCompact _ s).measure_lt_top.ne
  apply h.congr
  filter_upwards [grad_on M u s,grad_on M v s] with x hu hv
  simp [hu,hv]

def energy (v : E d → ℝ) := ∫ x in Ω, ‖grad M v x‖^2

theorem integrable_sq (v : E d → ℝ) :
    IntegrableOn (fun x => ‖grad M v x‖^2) Ω := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_pair M v v

theorem energy_lower (v : E d → ℝ) (s : T) :
    (∫ _x in K s, ‖(physicalCellNodalAffine M.complex v s).linear.toContinuousLinearMap‖^2)
      ≤ energy M v := by
  have h : (∫ _x in K s, ‖(physicalCellNodalAffine M.complex v s).linear.toContinuousLinearMap‖^2)
      = ∫ x in K s, ‖grad M v x‖^2 := by
    apply integral_congr_ae
    filter_upwards [grad_on M v s] with x hx
    simp [hx,affineRieszGradient]
  rw [h,convex_restrictVolume_eq_interior (K s) (convex_convexHull ℝ _)]
  exact setIntegral_mono_set (integrable_sq M v) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => M.interior_fit s hx)

end RitzPk.CornerV5.Placing
