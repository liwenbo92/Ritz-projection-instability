import RitzPk.ProductV5Square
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

include hΩ in
theorem cell_weight (s : T) (z : V) : ∃ b : ℝ, 0 < b ∧ H^2 ≤ b ∧
    ∀ x ∈ cell s, ‖x-z‖^2 ≤ b ∧ b ≤ 3*H^2 + 2*‖x-z‖^2 := by
  have hc := simplicialTopCellHull_isCompact M.complex s
  obtain ⟨w,hw⟩ := triangle_interior M s
  have ho : (Ω : Set V).Nonempty := ⟨w,M.interior_fit s hw⟩
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨w,interior_subset hw⟩
    (show ContinuousOn (fun x => ‖x-z‖) (cell s) by fun_prop)
  have hp := (max_bounds M hΩ ho)
  refine ⟨H^2 + ‖y-z‖^2,?_,le_add_of_nonneg_right (sq_nonneg _),?_⟩
  · have h := hp.1.trans_le hp.2.1
    positivity
  intro x hx
  have hd : ‖y-x‖ ≤ H := by
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem hc.isBounded hy hx).trans
      ((M.maxDiameter_isGreatest ho).2 (mem_range_self _))
  have hu : ‖y-z‖ ≤ H + ‖x-z‖ := by
    simpa only [dist_eq_norm] using (dist_triangle y x z).trans
      (add_le_add_left (show dist y x ≤ H by rwa [dist_eq_norm]) (dist x z))
  exact ⟨(pow_le_pow_left₀ (norm_nonneg _) (hm hx) 2).trans
    (le_add_of_nonneg_left (sq_nonneg _)),by linarith only [sq_nonneg (H-‖x-z‖),pow_le_pow_left₀ (norm_nonneg _) hu 2]⟩

def density (s : SmoothData Ω) (u : H01 Ω) (z x : V) :=
  H^2*(‖x-z‖^2 * hsquare s.f x + ‖H01_gradient Ω u x‖^2) + (H01_value Ω u x)^2

include hΩ in
theorem density_int (s : SmoothData Ω) (u : H01 Ω) (z : V) :
    IntegrableOn (density M s u z) (Ω : Set V) := by
  have hi : IntegrableOn (fun x => ‖x-z‖^2 * hsquare s.f x) (Ω : Set V) :=
    (((((continuous_id.sub continuous_const).norm).pow 2).mul (hsquare_cont s.smooth)).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  exact ((hi.add (grad_int u)).const_mul _).add (Lp.memLp (H01_value Ω u)).integrable_sq.integrableOn

theorem density_bound {y : V} {b : ℝ} (hb : H^2 ≤ b) (hx : ‖x-y‖^2 ≤ b)
    (hf : ContDiff ℝ ∞ f) :
    H^2 * hsquare (weight y * f) x ≤
      128*b*(H^2*(‖x-y‖^2 * hsquare f x + ‖gradient f x‖^2) + f x^2) := by
  have h := mul_le_mul_of_nonneg_left (weight_hess hf y x) (sq_nonneg H)
  have hv : 64*H^2 ≤ 128*b := by nlinarith
  have ht : 4*‖x-y‖^2 ≤ 128*b := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hv (sq_nonneg (f x))
  have h2 := mul_le_mul_of_nonneg_right hx (mul_nonneg (sq_nonneg H) (sq_nonneg ‖gradient f x‖))
  have h3 := mul_le_mul_of_nonneg_right ht (mul_nonneg (mul_nonneg (sq_nonneg H)
    (sq_nonneg ‖x-y‖)) (hsquare_nn f x))
  linarith only [h,h1,h2,h3]

end Assembly

end RitzPk.PlanarV5.Regular
