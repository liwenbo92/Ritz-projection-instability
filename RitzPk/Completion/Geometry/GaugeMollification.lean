import RitzPk.Completion.Geometry.RoughGauge
import RitzMain.Realization.LipschitzMollification

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.RoughGauge
open RitzMain.Analysis.Sobolev Set Metric MeasureTheory
open scoped NNReal Topology Convolution

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (A : RoughGauge Ω)

theorem lip_diff (x y : E d) : A.f x - A.f y ≤ 2 * dist x y := by
  have h := A.lip.dist_le_mul x y
  rw [Real.dist_eq] at h
  exact (le_abs_self _).trans (by simpa using h)

variable (φ : ContDiffBump (0 : E d))

def avg (x : E d) : ℝ := ∫ t : E d, φ.normed volume t * A.f (x-t)

theorem avg_eq :
    A.avg φ = (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] A.f) := by
  funext x
  rw [convolution_def]
  rfl

theorem avg_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (A.avg φ) := by
  rw [A.avg_eq,← LipschitzMollification.scalar_convolution_flip]
  exact φ.hasCompactSupport_normed.contDiff_convolution_right _
    (A.lip.continuous.locallyIntegrable (μ := volume)) φ.contDiff_normed

theorem avg_integrable (x : E d) :
    Integrable (fun t : E d => φ.normed volume t * A.f (x-t)) volume := by
  have hk : ContDiff ℝ (↑(⊤ : ℕ∞)) (φ.normed volume) := φ.contDiff_normed
  exact (hk.continuous.mul (A.lip.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.mul_right

/-- One inequality serves both the uniform Lipschitz estimate and the
positive increment. It only needs values in the support of the kernel. -/
theorem avg_difference (x y : E d) (b : ℝ)
    (h : ∀ t : E d, ‖t‖ < φ.rOut → b ≤ A.f (x-t) - A.f (y-t)) :
    b ≤ A.avg φ x - A.avg φ y := by
  unfold avg
  rw [← integral_sub (A.avg_integrable φ x) (A.avg_integrable φ y)]
  have hi := (φ.integrable_normed (μ := volume)).mul_const b
  have he : (∫ t : E d, φ.normed volume t * b) = b := by
    rw [integral_mul_const,φ.integral_normed,one_mul]
  refine he.ge.trans (integral_mono hi
    ((A.avg_integrable φ x).sub (A.avg_integrable φ y)) ?_)
  intro t
  change φ.normed volume t * b ≤ φ.normed volume t * A.f (x-t) - φ.normed volume t * A.f (y-t)
  by_cases ht : φ.normed volume t = 0
  · simp [ht]
  have hm : t ∈ Function.support (φ.normed volume) := ht
  rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hm
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (h t hm) (φ.nonneg_normed _)

theorem avg_lip (x y : E d) : A.avg φ x - A.avg φ y ≤ 2 * dist x y := by
  have h : -(2 * dist x y) ≤ A.avg φ y - A.avg φ x := by
    apply A.avg_difference
    intro t _
    have ht := A.lip_diff (x-t) (y-t)
    rw [dist_sub_right] at ht
    linarith only [ht]
  linarith only [h]

theorem avg_close (x : E d) : |A.avg φ x - A.f x| ≤ 2 * φ.rOut := by
  rw [← Real.dist_eq,A.avg_eq]
  apply φ.dist_normed_convolution_le A.lip.continuous.aestronglyMeasurable
  intro y hy
  have h := A.lip.dist_le_mul y x
  have hd : dist y x ≤ φ.rOut := (mem_ball.mp hy).le
  exact (show dist (A.f y) (A.f x) ≤ 2 * dist y x by simpa using h).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))

theorem avg_increase (hφ : φ.rOut ≤ A.r/2) (x : E d) (hx : |A.f x| ≤ A.r)
    (y : E d) (hy : dist y x ≤ A.r/2) (t : ℝ) (ht : 0 ≤ t) (hs : t ≤ A.r) :
    A.c*t ≤ A.avg φ (y + t • A.V x) - A.avg φ y := by
  apply A.avg_difference
  intro z hz
  rw [show y + t • A.V x - z = y - z + t • A.V x by abel]
  apply A.increase x hx (y-z) _ t ht hs
  have he : dist (y-z) y = ‖z‖ := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  linarith only [dist_triangle (y-z) y x,he,hz,hφ,hy]

end RitzPk.Completion.Geometry.P18.RoughGauge
