import RitzPk.MirandaV5Jacobian
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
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

include P in
theorem small_spin (hf : ContDiff ℝ ∞ f) :
    ∃ t : ℝ, 0 < t ∧ (∀ x ∈ K, 0 < 1+t^2*jac f x) ∧
      ∃ L : NNReal, (L:ℝ) < 1 ∧ LipschitzOnWith L (fun x => t • spin f x) K := by
  obtain ⟨C,hC⟩ := (spin_smooth hf).contDiffOn.exists_lipschitzOnWith
    (by simp) P.convex P.compact
  obtain ⟨M,hM⟩ := P.compact.exists_bound_of_continuousOn (jac_cont hf).continuousOn
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t * (C:ℝ) < 1 :=
    ((continuous_id.mul continuous_const).continuousWithinAt).eventually (gt_mem_nhds (by simp))
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t^2 * M < 1 :=
    (((continuous_id.pow 2).mul continuous_const).continuousWithinAt).eventually (gt_mem_nhds (by simp))
  obtain ⟨t,hl,hm,ht⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  change 0 < t at ht
  refine ⟨t,ht,?_,⟨t*C,by positivity⟩,hl,?_⟩
  · intro x hx
    have h := hM x hx
    rw [Real.norm_eq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 (sq_nonneg t)]
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg ht.le,← dist_eq_norm]
    change t * _ ≤ t * (C:ℝ) * _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC.dist_le_mul x hx y hy) ht.le

variable [Fintype ι]
theorem jac_nonneg (hs : P.Sides) (hf : ContDiff ℝ ∞ f) (ht : ZeroTrace Ω f) :
    0 ≤ ∫ x in (Ω : Set V), jac f x := by
  obtain ⟨t,hp,hd,L,hl,hL⟩ := P.small_spin hf
  have hc := (move_diff hf t).continuous
  have ht' : P.Tangent (fun x => t • spin f x) := by
    intro x hx i hi
    rw [real_inner_smul_right,P.tangent_spin hs hf ht x hx i hi,mul_zero]
  have hcov : (Ω : Set V) ⊆ move f t '' (Ω : Set V) :=
    P.covers ht' ((continuous_const (y:=t)).smul (spin_smooth hf).continuous) hl hL
  have hi : InjOn (move f t) (Ω : Set V) := small_inj hl hL
  have hvol := measureReal_mono (μ:=volume) hcov
    (measure_ne_top_of_subset (image_mono subset_closure)
      (P.compact.image hc).measure_lt_top.ne)
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume Ω.isOpen.measurableSet
    (fun x _ => (move_diff hf t x).hasFDerivAt.hasFDerivWithinAt) hi (fun _ => (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one,move_det hf] at he
  have hconst : IntegrableOn (fun _ : V => (1:ℝ)) (Ω : Set V) :=
    (continuous_const.continuousOn.integrableOn_compact P.compact).mono_set subset_closure
  have hj : IntegrableOn (jac f) (Ω : Set V) :=
    ((jac_cont hf).continuousOn.integrableOn_compact P.compact).mono_set subset_closure
  have hr : volume.real (Ω : Set V) ≤ ∫ x in (Ω : Set V), 1 + t^2*jac f x := by
    refine (hvol.trans_eq he).trans_eq ?_
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => abs_of_pos (hd x (subset_closure hx))
  rw [integral_add hconst (hj.const_mul (t^2)),integral_const_mul,setIntegral_const,
    smul_eq_mul,mul_one] at hr
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t^2 * ∫ x in (Ω : Set V), jac f x)
    (pow_pos hp 2)

theorem miranda (hs : P.Sides) (hf : ContDiff ℝ ∞ f) (ht : ZeroTrace Ω f) :
    (∫ x in (Ω : Set V), hsquare f x) ≤ ∫ x in (Ω : Set V), (lap f x)^2 := by
  have hj : IntegrableOn (jac f) (Ω : Set V) :=
    ((jac_cont hf).continuousOn.integrableOn_compact P.compact).mono_set subset_closure
  have hl : IntegrableOn (fun x => (lap f x)^2) (Ω : Set V) :=
    (P.lap_mem hf).integrable_sq
  have he : hsquare f = fun x => lap f x ^ 2 - 2 * jac f x := by
    ext x; linarith [square_eq hf x]
  rw [he,integral_sub hl (hj.const_mul 2),integral_const_mul]
  exact sub_le_self _ (mul_nonneg (by norm_num) (P.jac_nonneg hs hf ht))

end Polygon

end RitzPk.PlanarV5.Regular
