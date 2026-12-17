import RitzPk.RatioV5Main
import RitzPk.Certificates.CopiedEnergy
import RitzPk.Completion.Planar.All
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.PlanarV5.Copies
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
open Completion
variable {Ω : TopologicalSpace.Opens V} {G : PhysicalFrameGeometry 2}

theorem lower (w : TestFunction Ω ℝ ⊤) {x y : V}
    (hw : ∀ z, 0 ≤ w z) (hx : w x = 1) (hy : w y = 0) :
    1 ≤ maxHessian w * dist x y ^ 2 := by
  have hm : IsLocalMin (w : V → ℝ) y := Eventually.of_forall fun z => hy.le.trans (hw z)
  have h₀ := hm.fderiv_eq_zero
  have h₂ : ContDiff ℝ 2 (w : V → ℝ) := w.contDiff.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have h₁ : ContDiff ℝ 1 (fderiv ℝ w) := h₂.fderiv_right (by norm_num)
  have hb (u : V) : ‖fderiv ℝ (fderiv ℝ w) u‖ ≤ maxHessian w := by
    have h := hessian_majorant w u
    change ‖iteratedFDeriv ℝ (1+1) w u‖ ≤ _ at h
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
  have hh (z : V) (hz : z ∈ closedBall y (dist x y)) :
      ‖fderiv ℝ w z‖ ≤ maxHessian w * dist x y := by
    have h := (convex_univ : Convex ℝ (univ : Set V)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => h₁.differentiable_one x) (fun z _ => hb z) (mem_univ y) (mem_univ z)
    rw [h₀,sub_zero,← dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (hessian_nonneg w))
  have h := (convex_closedBall y (dist x y)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h₂.differentiable (by norm_num) z) hh (mem_closedBall_self dist_nonneg)
    (mem_closedBall.mpr (le_refl (dist x y)))
  rwa [hx,hy,sub_zero,norm_one,← dist_eq_norm,mul_assoc,← sq] at h

def all (φ : TestFunction G.parent ℝ ⊤) (J : ℕ) :=
  profileTestLinear G.outer (G.wordProfile φ J) (wordWeight (fun _ => 1))

theorem energy (h : G.count = 2) (φ : TestFunction G.parent ℝ ⊤) (J : ℕ) :
    ‖H01_gradient G.outer (H01_test G.outer (all φ J))‖ =
      ‖H01_gradient G.parent (H01_test G.parent φ)‖*(Real.sqrt 2)^J := by
  unfold all
  rw [G.copiedProfile_norm (by decide)]
  simp [PhysicalFrameGeometry.copiedNormBase,PhysicalFrameGeometry.copiedEnergyBase,h]

end RitzPk.PlanarV5.Copies
end
