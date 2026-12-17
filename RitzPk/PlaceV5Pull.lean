import RitzPk.PlaceV5Closed
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
variable (M : BoundaryFittedMesh Ω)
local notation "T" => simplicialTopCells M.complex
local notation "K" => simplicialTopCellHull M.complex

open scoped Pointwise
variable {U : TopologicalSpace.Opens (E d)} (N : BoundaryFittedMesh U)

def included (r : ℝ) : Prop :=
  ∀ s : T, s.val.image (fun x => r • x) ∈ N.complex.faces

def dilate (d : ℕ) (r : ℝ) : E d →ᵃ[ℝ] E d :=
  (r • LinearMap.id (R:=ℝ)).toAffineMap

theorem scaled_cell {r : ℝ} (hr : 0 < r) (hi : included M N r)
    (v w : E d → ℝ) (hv : ∀ z ∈ M.complex.vertices, w (r • z) = v z)
    (s : T) :
    ∃ t : simplicialTopCells N.complex,
      simplicialTopCellHull N.complex t = r • K s ∧
      physicalCellNodalAffine M.complex v s =
        (physicalCellNodalAffine N.complex w t).comp (dilate d r) := by
  have hin : Function.Injective (fun x : E d => r • x) := smul_right_injective _ hr.ne'
  let t : simplicialTopCells N.complex :=
    ⟨_,hi s,by rw [card_image_of_injective _ hin,s.property.2]⟩
  refine ⟨t,?_,ext_cell M s ?_⟩
  · change convexHull ℝ (↑(s.val.image (dilate d r)) : Set (E d)) = _
    rw [coe_image,← (dilate d r).image_convexHull]
    rfl
  intro x hx
  have h : x ∈ M.complex.vertices :=
    M.complex.down_closed s.property.1 (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _)
  rw [physicalCellNodalAffine_at_vertex _ _ _ hx,← hv x h]
  exact (physicalCellNodalAffine_at_vertex _ _ t (mem_image_of_mem (fun z : E d => r • z) hx)).symm

theorem scaled_grad {r : ℝ} (hr : 0 < r) (hi : included M N r)
    (v w : E d → ℝ) (hv : ∀ z ∈ M.complex.vertices, w (r • z) = v z) :
    ∀ᵐ x ∂volume.restrict Ω, ‖grad M v x‖^2 = r^2 * ‖grad N w (r • x)‖^2 := by
  apply on_cells M
  intro s
  obtain ⟨t,ht,hp⟩ := scaled_cell M N hr hi v w hv s
  have hh : (physicalCellNodalAffine M.complex v s).linear.toContinuousLinearMap =
      r • (physicalCellNodalAffine N.complex w t).linear.toContinuousLinearMap := by
    rw [hp]
    ext x
    exact map_smul (physicalCellNodalAffine N.complex w t).linear r x
  have h0 := grad_on M v s
  rw [convex_restrictVolume_eq_interior (K s) (convex_convexHull ℝ _)] at h0 ⊢
  filter_upwards [h0,ae_restrict_mem (μ:=volume) (isOpen_interior (s:=K s)).measurableSet] with x hx hi'
  have ha : r • x ∈ interior (simplicialTopCellHull N.complex t) := by
    rw [ht,interior_smul₀ hr.ne']
    exact ⟨x,hi',rfl⟩
  have he : physicalNodalInterpolant N.complex w =ᶠ[𝓝 (r • x)] physicalCellNodalAffine N.complex w t :=
    Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp ha)
      (physicalNodalInterpolant_on_cell N.complex w t)
  have hn : grad N w (r • x) = affineRieszGradient (physicalCellNodalAffine N.complex w t) := by
    rw [← affine_gradient_eq_riesz _ (r • x)]
    unfold grad gradient
    rw [he.fderiv_eq]
  rw [hx,hn]
  simp only [affineRieszGradient,LinearIsometryEquiv.norm_map,hh,norm_smul,
    Real.norm_of_nonneg hr.le,mul_pow]

theorem scaled_energy {r : ℝ} (hr : 0 < r) (hi : included M N r)
    (v w : E d → ℝ) (hv : ∀ z ∈ M.complex.vertices, w (r • z) = v z) (hd : 2 ≤ d) :
    (∫ x in r • (Ω : Set (E d)), ‖grad N w x‖^2) = r^(d-2) * energy M v := by
  have he := integral_congr_ae (scaled_grad M N hr hi v w hv)
  rw [integral_const_mul,Measure.setIntegral_comp_smul_of_pos volume (fun x => ‖grad N w x‖^2)
    (Ω : Set (E d)) hr,smul_eq_mul] at he
  unfold energy
  rw [he,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]
  rw [show Module.finrank ℝ (E d) = d by simp [E],← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

end RitzPk.CornerV5.Placing
