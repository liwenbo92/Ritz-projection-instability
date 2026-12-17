import RitzPk.PlaceV5Gradient
import Mathlib.Tactic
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

theorem ext_cell (s : T) {p q : E d →ᵃ[ℝ] ℝ} (he : ∀ x ∈ s.val, p x = q x) :
    p = q := by
  apply AffineMap.ext_on (s:=(s.val : Set (E d)))
  · have hn : Nonempty ↥s.val := Finset.Nonempty.to_subtype
      (Finset.card_pos.mp (by rw [s.property.2]; omega))
    have h := (M.complex.indep s.property.1).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [E,s.property.2])
    simpa using h
  exact he

theorem combine (v w : E d → ℝ) (a b : ℝ) (s : T) :
    physicalCellNodalAffine M.complex (a • v + b • w) s =
    a • physicalCellNodalAffine M.complex v s + b • physicalCellNodalAffine M.complex w s := by
  apply ext_cell M s
  intro x hx
  simp [physicalCellNodalAffine_at_vertex _ _ _ hx]

theorem grad_combine (v w : E d → ℝ) (a b : ℝ) :
    ∀ᵐ x ∂volume.restrict Ω, grad M (a • v + b • w) x = a • grad M v x + b • grad M w x := by
  apply on_cells M
  intro s
  filter_upwards [grad_on M (a • v + b • w) s,grad_on M v s,grad_on M w s] with x hx hv hw
  rw [hx,hv,hw,combine]
  unfold affineRieszGradient
  rw [← map_smul (InnerProductSpace.toDual ℝ (E d)).symm,← map_smul (InnerProductSpace.toDual ℝ (E d)).symm,← map_add]
  rfl

def physicalForm (v w : E d → ℝ) : Form :=
  ⟨energy M v,∫ z in Ω, ⟪grad M v z,grad M w z⟫,energy M w⟩

theorem physical_Q (v w : E d → ℝ) (a b : ℝ) :
    (physicalForm M v w).Q a b = energy M (a • v + b • w) := by
  let f := fun z => a^2 * ‖grad M v z‖^2
  let g := fun z => (2*a*b) * ⟪grad M v z,grad M w z⟫
  let h := fun z => b^2 * ‖grad M w z‖^2
  have hf : IntegrableOn f Ω := (integrable_sq M v).const_mul _
  have hg : IntegrableOn g Ω := (integrable_pair M v w).const_mul _
  have hh : IntegrableOn h Ω := (integrable_sq M w).const_mul _
  calc
    _ = ∫ z in Ω, f z + g z + h z := by
      rw [integral_add (show Integrable (fun z => f z + g z) (volume.restrict Ω) from hf.add hg) hh,integral_add hf hg]
      simp only [Form.Q,physicalForm,energy,f,g,h,integral_const_mul]
      ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [grad_combine M v w a b] with x hx
      rw [hx,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul]
      simp only [mul_pow,Real.norm_eq_abs,sq_abs,f,g,h]
      ring

theorem weak_energy {U : TopologicalSpace.Opens (E d)} (u : H01 U) (v : E d → ℝ)
    (he : H01_value U u =ᵐ[volume.restrict Ω] physicalNodalInterpolant M.complex v) :
    (∫ x in Ω, ‖H01_gradient U u x‖^2) = energy M v := by
  apply integral_congr_ae
  apply on_cells M
  intro s
  have ha : H01_value U u =ᵐ[volume.restrict (K s)] physicalCellNodalAffine M.complex v s := by
    rw [convex_restrictVolume_eq_interior (K s) (convex_convexHull ℝ _)]
    apply (he.filter_mono (ae_mono (Measure.restrict_mono (M.interior_fit s) le_rfl))).trans
    filter_upwards [ae_restrict_mem (μ:=volume) (isOpen_interior (s:=K s)).measurableSet] with x hx
    exact physicalNodalInterpolant_on_cell _ _ _ (interior_subset hx)
  filter_upwards [H01_gradient_eq_affineRieszGradient_ae_on_convex U u (K s)
    (convex_convexHull ℝ _) _ ha,grad_on M v s] with x hx hv
  rw [hx,hv]

end RitzPk.CornerV5.Placing
