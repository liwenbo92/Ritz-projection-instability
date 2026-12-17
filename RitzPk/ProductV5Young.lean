import RitzPk.ProductV5Interpolate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

open RitzMain.Geometry AffineInterpolation CornerV5 LocalEnergy Completion Polygon
namespace Assembly
variable {ι : Type} (P : Polygon Ω ι) (M : BoundaryFittedMesh Ω)
variable (hΩ : Bornology.IsBounded (Ω : Set V)) {κ : ℝ}
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)
local notation "μ" => volume.restrict (Ω : Set V)
local notation "Aff" => V →ᵃ[ℝ] ℝ

def cost (u : H01 Ω) (z x : V) :=
  3*H^2 * ‖H01_gradient Ω u x‖^2 + 2 * (‖x-z‖^2 * ‖H01_gradient Ω u x‖^2)

include hΩ in
theorem moment_int (u : H01 Ω) {z : V} (hz : z ∈ Ω) :
    IntegrableOn (fun x => ‖x-z‖^2 * ‖H01_gradient Ω u x‖^2) (Ω : Set V) := by
  apply Integrable.bdd_mul (c:=diam (Ω : Set V)^2) (grad_int u) (by fun_prop)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _),← dist_eq_norm]
  exact pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hΩ hx hz) _

include hΩ in
theorem cost_int (u : H01 Ω) {z : V} (hz : z ∈ Ω) : IntegrableOn (cost M u z) (Ω : Set V) :=
  ((grad_int u).const_mul _).add ((moment_int hΩ u hz).const_mul _)

include hΩ in
theorem cost_eq (u : H01 Ω) {z : V} (hz : z ∈ Ω) :
    (∫ x in (Ω : Set V), cost M u z x) = 3*H^2*‖H01_gradient Ω u‖^2 + 2*moment u z := by
  unfold cost
  rw [integral_add ((grad_int u).const_mul _) ((moment_int hΩ u hz).const_mul _),
    integral_const_mul,integral_const_mul,gradient_sq]
  rfl

theorem pair_int (u v : H01 Ω) :
    IntegrableOn (fun x => inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) (Ω : Set V) :=
  (L2.integrable_inner (𝕜:=ℝ) (H01_gradient Ω u) (H01_gradient Ω v)).integrableOn

theorem local_int (hf : IntegrableOn f (Ω : Set V)) (t : T) : IntegrableOn f (cell t) := by
  rw [IntegrableOn,convex_restrictVolume_eq_interior (cell t) (convex_convexHull ℝ _)]
  exact hf.mono_set (M.interior_fit t)

theorem young_point {b : ℝ} (hb : 0 < b) (a c : V) :
    b * (8 * inner ℝ a c) ≤ b * (b * ‖a‖^2) + 16 * ‖c‖^2 := by
  linarith only [mul_le_mul_of_nonneg_left (real_inner_le_norm a c) hb.le,
    sq_nonneg (b*‖a‖-4*‖c‖)]

include hΩ in
theorem young (u v : H01 Ω) (t : T) {b : ℝ} (hb : 0 < b) {z : V} (hz : z ∈ Ω)
    (hr : ∀ x ∈ cell t, b ≤ 3*H^2+2*‖x-z‖^2) {A : ℝ}
    (he : (∫ x in cell t, ‖H01_gradient Ω v x‖^2) ≤ 27*κ^2 * (128*b*A)) :
    8 * (∫ x in cell t, inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) ≤
      (∫ x in cell t, cost M u z x) + 55296*κ^2*A := by
  have hi := local_int M (pair_int u v) t
  have hc := local_int M (cost_int M hΩ u hz) t
  have hg := local_int M (grad_int v) t
  have h : (∫ x in cell t, b * (8 * inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x))) ≤
      ∫ x in cell t, b * cost M u z x + 16 * ‖H01_gradient Ω v x‖^2 := by
    apply setIntegral_mono_on ((hi.const_mul _).const_mul _)
      ((hc.const_mul _).add (hg.const_mul _)) (simplicialTopCellHull_measurableSet _ t)
    intro x hx
    refine (young_point hb _ _).trans ?_
    simp only [Pi.add_apply,cost]
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hr x hx) (sq_nonneg ‖H01_gradient Ω u x‖)) hb.le]
  rw [integral_add (hc.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hb
  linarith only [he,h]

end Assembly

end RitzPk.PlanarV5.Regular
