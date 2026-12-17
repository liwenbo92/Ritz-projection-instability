import RitzPk.CopiesV9Small
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.PlanarV5.Copies
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
open Completion
variable {Ω : TopologicalSpace.Opens V} {G : PhysicalFrameGeometry 2}

theorem scaled {s δ H C τ : ℝ} (j : ℕ) (w : TestFunction Ω ℝ ⊤)
    (hs : 0 < s) (hd : 0 < δ) (hc : 0 < C)
    (hl : δ*s ≤ H) (hh : 1 ≤ maxHessian w * (s*τ^j*C)^2) :
    (δ/C)^2 ≤ H^2 * maxHessian w * τ^(2*j) := by
  have hm := hessian_nonneg w
  calc
    _ ≤ (δ/C)^2 * (maxHessian w * (s*τ^j*C)^2) := le_mul_of_one_le_right (sq_nonneg _) hh
    _ = (δ*s)^2 * maxHessian w * τ^(2*j) := by rw [mul_comm 2 j,pow_mul]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hd hs).le hl 2) hm)
        (by rw [mul_comm 2 j,pow_mul]; exact sq_nonneg _)

end RitzPk.PlanarV5.Copies
end
