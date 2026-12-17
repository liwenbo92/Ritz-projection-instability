import RitzPk.ProductV5Bound
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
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

def field (u : H01 Ω) (j : Fin 2) (x : V) := inner ℝ (H01_gradient Ω u x) (B j)

theorem field_loc (u : H01 Ω) (j : Fin 2) : LocallyIntegrable (field u j) volume := by
  have h := (innerSL ℝ (B j)).comp_memLp (H01_gradient Ω u)
  simp only [Function.comp_def,innerSL_apply_apply,real_inner_comm _ (B j)] at h
  exact h.locallyIntegrable (by norm_num)

theorem field_deriv (ha : WeakHessian u A) {h : ℝ} (hh : 0 < h)
    (hx : closedBall x h ⊆ (Ω : Set V)) (i j : Fin 2) :
    D (B i) (conv (field u j) (rho h)) x =
      ∫ y in (Ω : Set V), A i j y * rho h (x-y) := by
  have hs : tsupport (fun y => rho h (x-y)) ⊆ (Ω : Set V) := by
    refine (closure_minimal ?_ isClosed_closedBall).trans hx
    intro y hy
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact (lt_of_not_ge (fun he => hy (rho_zero hh he))).le
  let φ : TestFunction Ω ℝ ⊤ := ⟨fun y => rho h (x-y),shifted_smooth h x,
    (rho_compact hh).comp_homeomorph (Homeomorph.subLeft x),hs⟩
  have hd (y : V) : D (B i) (φ : V → ℝ) y = -D (B i) (rho h) (x-y) := by
    have he : (φ : V → ℝ) = rho h ∘ (fun t => x-t) := rfl
    have ht : HasFDerivAt (fun t => x-t) (-ContinuousLinearMap.id ℝ V) y := by
      simpa using! (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
    rw [directional,he,((diff (rho_smooth h) (x-y)).hasFDerivAt.comp y ht).fderiv]
    simp [directional]
  have hb := ha i j φ
  simp_rw [hd,mul_neg,integral_neg] at hb
  rw [conv_d (field_loc u j) (rho_compact hh) (rho_smooth h),conv_eq]
  refine Eq.trans ?_ (neg_injective hb)
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : y ∉ tsupport (φ : V → ℝ) := fun he => hy (hs he)
  have he := hd y
  rw [directional,fderiv_of_notMem_tsupport ℝ hn] at he
  have h0 : D (B i) (rho h) (x-y) = 0 := by simpa using he.symm
  rw [h0,mul_zero]

theorem field_bound (ha : WeakHessian u A)
    (hb : ∀ i j, ∀ᵐ x ∂μ, |A i j x| ≤ (C:ℝ))
    {h : ℝ} (hh : 0 < h) (hx : closedBall x h ⊆ (Ω : Set V)) (i j : Fin 2) :
    |D (B i) (conv (field u j) (rho h)) x| ≤ (C:ℝ) := by
  rw [field_deriv ha hh hx]
  have hi : Integrable (fun y => (C:ℝ)*rho h (x-y)) :=
    ((integrable_comp_sub_left _ _).mpr
      ((rho_smooth h).continuous.integrable_of_hasCompactSupport (rho_compact hh))).const_mul _
  have he : (∫ y, (C:ℝ)*rho h (x-y)) = (C:ℝ) := by
    rw [integral_const_mul,integral_sub_left_eq_self,rho_int hh,mul_one]
  refine le_trans ?_ (le_trans (setIntegral_le_integral (s:=(Ω : Set V)) hi
    (Eventually.of_forall fun _ => mul_nonneg C.coe_nonneg (rho_nn _ _))) he.le)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi.integrableOn
  filter_upwards [hb i j] with y hy
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rho_nn _ _)]
  exact mul_le_mul_of_nonneg_right hy (rho_nn _ _)

end Polygon

end RitzPk.PlanarV5.Regular
