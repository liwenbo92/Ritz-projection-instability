import RitzPk.MirandaV5Tangent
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

theorem mixed (hf : ContDiff ℝ ∞ f) (u v x : V) :
    D u (D v f) x = D v (D u f) x := by
  rw [hess hf,hess hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)) u v

def jac (f : V → ℝ) (x : V) :=
  D e₀ (D e₀ f) x * D e₁ (D e₁ f) x - D e₀ (D e₁ f) x ^ 2

def hsquare (f : V → ℝ) (x : V) :=
  ∑ i, ∑ j, D (B i) (D (B j) f) x ^ 2

theorem square_eq (hf : ContDiff ℝ ∞ f) (x : V) :
    lap f x ^ 2 = hsquare f x + 2 * jac f x := by
  simp only [polynomialLaplacian,basisLaplacian,hsquare,jac,Finset.sum_apply,Fin.sum_univ_two,
    mixed hf e₁ e₀]
  ring

theorem jac_cont (hf : ContDiff ℝ ∞ f) : Continuous (jac f) :=
  (((smoothD (smoothD hf e₀) e₀).continuous).mul
    (smoothD (smoothD hf e₁) e₁).continuous).sub
      ((smoothD (smoothD hf e₁) e₀).continuous.pow 2)

theorem spin_deriv (hf : ContDiff ℝ ∞ f) (x u : V) :
    fderiv ℝ (spin f) x u = D u (D e₀ f) x • e₁ - D u (D e₁ f) x • e₀ := by
  have he := (((diff (smoothD hf e₀) x).hasFDerivAt.smul_const e₁).sub
    ((diff (smoothD hf e₁) x).hasFDerivAt.smul_const e₀)).fderiv
  change fderiv ℝ ((fun y => D e₀ f y • e₁) - fun y => D e₁ f y • e₀) x u = _
  rw [he]
  simp [directional]

def move (f : V → ℝ) (t : ℝ) (x : V) := x + t • spin f x

theorem move_diff (hf : ContDiff ℝ ∞ f) (t : ℝ) : Differentiable ℝ (move f t) :=
  (contDiff_id.add ((contDiff_const (c:=t)).smul (spin_smooth hf))).differentiable (by simp)

theorem move_det (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : V) :
    (fderiv ℝ (move f t) x).det = 1 + t^2 * jac f x := by
  have he (v : V) : fderiv ℝ (move f t) x v = v + t • fderiv ℝ (spin f) x v := by
    have hd := ((hasFDerivAt_id (𝕜:=ℝ) x).add
      (((spin_smooth hf).differentiable (by simp) x).hasFDerivAt.const_smul t)).fderiv
    change fderiv ℝ (id + t • spin f) x v = _
    rw [hd]
    simp
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change LinearMap.det (fderiv ℝ (move f t) x).toLinearMap = _
  rw [← LinearMap.det_toMatrix b,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,b,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis,OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.coe_coe,he,spin_deriv hf,inner_add_right,real_inner_smul_right,
    inner_sub_right,OrthonormalBasis.inner_eq_ite,jac,mixed hf e₁ e₀]
  norm_num
  ring

end Polygon

end RitzPk.PlanarV5.Regular
