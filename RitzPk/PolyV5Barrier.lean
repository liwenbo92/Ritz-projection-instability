import RitzPk.PolyV5Polygon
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

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

def center (a : ι × ι) := (P.corner a.1 a.2).choose
def coeff (a : ι × ι) := (P.corner a.1 a.2).choose_spec.2.choose
def scale (a : ι × ι) := 1 + (2*P.coeff a + 1)^2
def shift (a : ι × ι) (h : ℝ) := P.center a - h • P.n a.1
def term (h : ℝ) (a : ι × ι) := P.scale a • pole h (P.n a.1) (P.shift a h)

theorem numer (a : ι × ι) (h : ℝ) (x : V) :
    lin (P.n a.1) (P.shift a h) x = P.gap a.1 x + h := by
  have he : P.gap a.1 (P.center a) = 0 := (P.corner a.1 a.2).choose_spec.1
  simp only [gap,lin,shift,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    P.unit] at he ⊢
  linarith

theorem scale_pos (a : ι × ι) : 0 < P.scale a := by
  unfold scale
  positivity

theorem term_smooth (hh : 0 < h) (a : ι × ι) : ContDiff ℝ ∞ (P.term h a) :=
  contDiff_const.smul (pole_smooth _ _ hh)

theorem term_pos (hh : 0 < h) (hx : x ∈ K) (a : ι × ι) : 0 < P.term h a x := by
  simp only [term,pole,Pi.smul_apply,smul_eq_mul,Pi.div_apply,numer]
  exact mul_pos (P.scale_pos a) (div_pos (add_pos_of_nonneg_of_pos (P.gap_nn _ hx) hh)
    (den_pos _ hh _))

theorem term_neg (hh : 0 < h) (hx : x ∈ K) (a : ι × ι) : lap (P.term h a) x < 0 := by
  have hp := P.term_pos hh hx a
  simp only [term,Pi.smul_apply,smul_eq_mul] at hp
  have hl := lap_pole (P.n a.1) (P.shift a h) hh x
  rw [term,lap_scale (pole_smooth _ _ hh),Pi.smul_apply,smul_eq_mul]
  apply neg_of_mul_neg_left _ (sq_nonneg (den h (P.shift a h) x))
  rw [mul_assoc,hl,mul_left_comm]
  exact mul_neg_of_neg_of_pos (by nlinarith) hp

theorem term_large (hh : 0 < h) (hx : x ∈ K) (i j : ι) (hne : i ≠ j)
    (hi : P.gap i x ≤ h) (hj : P.gap j x ≤ h) : 1 ≤ h * P.term h (i,j) x := by
  let a := (i,j)
  have hC : 0 ≤ P.coeff a := (P.corner i j).choose_spec.2.choose_spec.1
  have hdist : ‖x-P.center a‖ ≤ P.coeff a * (P.gap i x + P.gap j x) :=
    (P.corner i j).choose_spec.2.choose_spec.2 x hx hne
  have hd : ‖x-P.shift a h‖ ≤ (2*P.coeff a+1)*h := by
    rw [shift,sub_sub_eq_add_sub,add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hh.le,P.unit]
    linear_combination hdist + P.coeff a * hi + P.coeff a * hj
  change 1 ≤ h * P.term h a x
  simp only [term,pole,Pi.smul_apply,smul_eq_mul,Pi.div_apply,numer,← mul_div_assoc]
  rw [le_div_iff₀ (den_pos _ hh _),one_mul]
  have h1 : den h (P.shift a h) x ≤ P.scale a * h^2 := by
    unfold den scale
    linear_combination pow_le_pow_left₀ (norm_nonneg _) hd 2
  exact h1.trans (by nlinarith [mul_nonneg (mul_pos hh (P.scale_pos a)).le (P.gap_nn a.1 hx)])

theorem term_limit (a : ι × ι) (hx : x ∈ Ω) :
    Tendsto (fun h => P.term h a x) (𝓝 (0:ℝ)) (𝓝 (P.term 0 a x)) := by
  have hd : x ≠ P.center a := by
    intro e
    have hpos : 0 < P.gap a.1 x := (P.inside x).mp hx a.1
    rw [e,show P.gap a.1 (P.center a) = 0 from (P.corner a.1 a.2).choose_spec.1] at hpos
    exact lt_irrefl _ hpos
  have hq : den 0 (P.shift a 0) x ≠ 0 := by simp [den,shift,sub_ne_zero.mpr hd]
  apply ContinuousAt.tendsto
  simp only [term,pole,Pi.smul_apply,smul_eq_mul,Pi.div_apply,numer]
  exact continuousAt_const.mul ((continuousAt_const.add continuousAt_id).div
    (by unfold den shift; fun_prop) hq)

end Polygon

end RitzPk.PlanarV5.Regular
