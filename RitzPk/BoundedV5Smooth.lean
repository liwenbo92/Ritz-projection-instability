import RitzPk.BoundedV5Fields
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

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

variable {F : V → V}
local notation "e₀" => B (0 : Fin 2)
local notation "e₁" => B (1 : Fin 2)
local notation "μ" => volume.restrict (Ω : Set V)
open WeakPairMollification
open scoped Convolution NNReal
variable {u : H01 Ω} {A : MatrixL2 Ω} {C : ℝ≥0}

open ContinuousLinearMap
variable {G : V → V}

def mollify (u : H01 Ω) (b : ContDiffBump (0:V)) :=
  (H01_value Ω u : V → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] (b.normed volume)

theorem compare_grad (hg : H01_gradient Ω u =ᵐ[μ] G)
    (b : ContDiffBump (0:V)) (hx : ball x b.rOut ⊆ (Ω : Set V)) :
    gradient (mollify u b) x = (b.normed volume ⋆[lsmul ℝ ℝ,volume] G) x := by
  have he := gradient_convolution_eq u.val (H01_hasWeakGradientL2 Ω u.property)
    (b.contDiff_normed («μ»:=volume)) b.hasCompactSupport_normed x
  refine he.trans ?_
  rw [convolution_lsmul_swap,convolution_lsmul_swap]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hg] with y hy
  by_cases h : y ∈ ball x b.rOut
  · exact congrArg (fun t : V => b.normed volume (x-y) • t) (hy (hx h))
  have hz : b.normed volume (x-y) = 0 := by
    by_contra hn
    have hm : x-y ∈ Function.support (b.normed volume) := hn
    rw [b.support_normed_eq,mem_ball,dist_zero_right] at hm
    exact h (by simpa only [mem_ball,dist_comm y x,dist_eq_norm] using hm)
  simp [hz]

def approxBump (n : ℕ) : ContDiffBump (0:V) :=
  ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity,half_lt_self (by positivity)⟩

theorem shrink : Tendsto (fun n => (approxBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem uniform_grad (hg : H01_gradient Ω u =ᵐ[μ] G) (hl : LipschitzWith C G) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℝ (mollify u (approxBump n)))
      (fun y => InnerProductSpace.toDual ℝ V (G y)) atTop (Ω : Set V) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he y hy
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen y hy
  refine ⟨ball y (r/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),?_⟩
  have hε := (shrink.const_mul (C:ℝ)).eventually (gt_mem_nhds (by simpa using he : (C:ℝ)*0 < ε))
  filter_upwards [shrink.eventually (gt_mem_nhds (half_pos hr)),hε] with n hn hnε
  intro t ht
  let b := approxBump n
  have hb : ball t b.rOut ⊆ (Ω : Set V) := by
    intro z hz
    apply hsub
    rw [mem_ball]
    have hd : dist z t < r/2 := (mem_ball.mp hz).trans hn
    linarith [mem_ball.mp ht,dist_triangle z t y]
  rw [dist_comm,← (InnerProductSpace.toDual ℝ V).symm.isometry.dist_eq,
    LinearIsometryEquiv.symm_apply_apply]
  change dist (gradient (mollify u b) t) (G t) < ε
  rw [compare_grad hg b hb]
  refine lt_of_le_of_lt ?_ hnε
  apply ContDiffBump.dist_normed_convolution_le (φ:=b) hl.continuous.aestronglyMeasurable
  intro w hw
  exact (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hw).le C.coe_nonneg)

theorem value_limit (hf : Continuous f) (hu : H01_value Ω u =ᵐ[volume] f) (x : V) :
    Tendsto (fun n => mollify u (approxBump n) x) atTop (𝓝 (f x)) := by
  apply (ContDiffBump.convolution_tendsto_right_of_continuous («μ»:=volume) shrink hf x).congr
  intro n
  rw [mollify,LipschitzMollification.scalar_convolution_flip,
    convolution_lsmul_swap,convolution_lsmul_swap]
  apply integral_congr_ae
  filter_upwards [hu] with y hy
  rw [hy]

theorem derivative_rep (hf : Continuous f) (hu : H01_value Ω u =ᵐ[volume] f)
    (hg : H01_gradient Ω u =ᵐ[μ] G) (hl : LipschitzWith C G) (hx : x ∈ Ω) :
    HasFDerivAt f (InnerProductSpace.toDual ℝ V (G x)) x := by
  apply hasFDerivAt_of_tendstoLocallyUniformlyOn Ω.isOpen (uniform_grad hg hl)
    _ (fun y _ => value_limit hf hu y) hx
  intro n y _
  have hd : ContDiff ℝ ∞ (mollify u (approxBump n)) :=
    (approxBump n).hasCompactSupport_normed.contDiff_convolution_right _
      (functionL2_locallyIntegrable (H01_value Ω u)) (approxBump n).contDiff_normed
  exact (diff hd y).hasFDerivAt

end Polygon

end RitzPk.PlanarV5.Regular
