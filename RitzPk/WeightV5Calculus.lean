import RitzPk.TaylorV5Triangle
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

open Polygon
variable {S : Set V} {y : V}
local notation "I" => Icc (0:ℝ) 1

theorem dprod (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a b x : V) :
    D a (D b (f*g)) x =
      D a (D b f) x * g x + D b f x * D a g x + (D a f x * D b g x + f x * D a (D b g) x) := by
  have h1 : ContDiff ℝ ∞ (D b f * g) := (smoothD hf b).mul hg
  have h2 : ContDiff ℝ ∞ (f * D b g) := hf.mul (smoothD hg b)
  rw [dmul hf hg,directional_add a (diff h1) (diff h2),dmul (smoothD hf b) hg,dmul hf (smoothD hg b)]
  rfl

theorem component_le (f : V → ℝ) (i : Fin 2) (x : V) :
    D (B i) f x ^2 ≤ ‖gradient f x‖^2 := by
  have h := dir_sq (B i) f x
  simp only [OrthonormalBasis.norm_eq_one,one_pow,mul_one,pow_two (D _ f _)] at h
  rw [← real_inner_self_eq_norm_sq,inner_gradients_eq_sum B,pow_two]
  exact h

theorem coord_sq (z x : V) (a : V) (ha : ‖a‖ ≤ 1) : lin a z x ^ 2 ≤ ‖x-z‖^2 := by
  rw [lin,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ha)) _

theorem coord_sum (z x : V) : (∑ i, lin (B i) z x ^2) = ‖x-z‖^2 := by
  have h := OrthonormalBasis.sum_inner_mul_inner B (x-z) (x-z)
  rw [real_inner_self_eq_norm_sq] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [lin,real_inner_comm (x-z),pow_two]

theorem coord_lap (hf : ContDiff ℝ ∞ f) (z a x : V) :
    lap (lin a z * f) x = lin a z x * lap f x + 2 * D a f x := by
  rw [lap_mul (lin_smooth _ _) hf,lap_lin,zero_mul,zero_add]
  have hd := congrFun (dlin a z (gradient f x)) x
  rw [real_inner_comm,inner_gradient_left] at hd
  unfold directional at *
  rw [hd]

theorem coord_mixed (hf : ContDiff ℝ ∞ f) (z a x : V) (i j : Fin 2) :
    D (B i) (D (B j) (lin a z * f)) x =
      inner ℝ a (B j) * D (B i) f x + inner ℝ a (B i) * D (B j) f x +
        lin a z x * D (B i) (D (B j) f) x := by
  rw [dprod (lin_smooth _ _) hf,dlin,dlin]
  simp [directional]
  ring

theorem sq3 (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

theorem coord_entry (hf : ContDiff ℝ ∞ f) (z x : V) (a i j : Fin 2) :
    lin (B a) z x ^2 * D (B i) (D (B j) f) x ^2 ≤
      3 * D (B i) (D (B j) (lin (B a) z * f)) x ^2 + 6 * ‖gradient f x‖^2 := by
  let A := inner ℝ (B a) (B j) * D (B i) f x
  let B' := inner ℝ (B a) (B i) * D (B j) f x
  have hb (k l : Fin 2) : (inner ℝ (B a) (B k) * D (B l) f x)^2 ≤ ‖gradient f x‖^2 := by
    rw [OrthonormalBasis.inner_eq_ite]
    split
    · rw [one_mul]; exact component_le _ _ _
    · simp
  let C := D (B i) (D (B j) (lin (B a) z * f)) x
  have he : lin (B a) z x * D (B i) (D (B j) f) x = -A + -B' + C := by
    unfold C A B'
    rw [coord_mixed hf]; ring
  rw [← mul_pow,he]
  refine (sq3 _ _ _).trans ?_
  simp only [neg_sq,A,B',C]
  linarith only [hb j i,hb i j]

end RitzPk.PlanarV5.Regular
