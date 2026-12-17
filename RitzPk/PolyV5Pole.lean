import RitzPk.PolyV5Multiply
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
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

def lin (n z x : V) := inner ℝ n (x-z)
def den (h : ℝ) (z x : V) := h^2 + ‖x-z‖^2
def pole (h : ℝ) (n z : V) := lin n z / den h z

variable {h : ℝ} (n z : V)
theorem lin_smooth : ContDiff ℝ ∞ (lin n z) :=
  contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)

theorem dlin (v : V) : D v (lin n z) = fun _ => inner ℝ n v := by
  ext x
  have e : lin n z = fun x => innerSL ℝ n x - inner ℝ n z := by
    ext; simp [lin,inner_sub_right]
  unfold directional
  rw [e, ((innerSL ℝ n).hasFDerivAt.sub_const _).fderiv]
  rfl

theorem lap_lin (x : V) : lap (lin n z) x = 0 := by
  simp only [polynomialLaplacian,basisLaplacian,Finset.sum_apply,dlin]
  simp [directional]

theorem den_smooth (h : ℝ) : ContDiff ℝ ∞ (den h z) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)

theorem den_pos (hh : 0 < h) (x : V) : 0 < den h z x := by
  unfold den
  positivity

theorem dden (h : ℝ) (x v : V) : D v (den h z) x = 2 * inner ℝ (x-z) v := by
  have e := (((hasFDerivAt_id (𝕜:=ℝ) x).sub_const z).norm_sq.const_add (h^2))
  simp only [id_eq] at e
  unfold directional den
  rw [e.fderiv]
  simp [inner_sub_left]

theorem grad_den (h : ℝ) (x : V) : gradient (den h z) x = (2:ℝ) • (x-z) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,real_inner_smul_left]
  exact dden z h x v

theorem lap_den (h : ℝ) (x : V) : lap (den h z) x = 4 := by
  have e (v : V) : D v (den h z) = (2:ℝ) • lin v z := by
    ext y
    simp [dden,lin,real_inner_comm v]
  simp only [polynomialLaplacian,basisLaplacian,Finset.sum_apply,e,
    directional_smul _ _ (diff (lin_smooth _ _)),dlin,Pi.smul_apply,smul_eq_mul,
    real_inner_self_eq_norm_sq,OrthonormalBasis.norm_eq_one,Fin.sum_univ_two]
  norm_num

theorem pole_smooth (hh : 0 < h) : ContDiff ℝ ∞ (pole h n z) :=
  (lin_smooth n z).div (den_smooth z h) fun x => (den_pos z hh x).ne'

theorem lap_pole (hh : 0 < h) (x : V) :
    lap (pole h n z) x * (den h z x)^2 = -8*h^2*pole h n z x := by
  have hp := pole_smooth n z hh
  have hq := den_smooth z h
  have eq : pole h n z * den h z = lin n z := by
    ext y
    exact div_mul_cancel₀ _ (den_pos z hh y).ne'
  have eq' := congrFun eq x
  rw [Pi.mul_apply] at eq'
  have ha := lap_mul hp hq x
  rw [eq,lap_lin,lap_den,grad_den,map_smul,smul_eq_mul] at ha
  have hd := congrFun (dmul hp hq (x-z)) x
  rw [eq,dlin,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,dden,real_inner_self_eq_norm_sq] at hd
  change lin n z x = fderiv ℝ _ x (x-z) * _ + _ at hd
  rw [← eq'] at hd
  unfold den at *
  linear_combination -(h^2 + ‖x-z‖^2) * ha + 4 * hd

end RitzPk.PlanarV5.Regular
