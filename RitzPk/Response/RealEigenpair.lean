import RitzPk.Response.FiniteTree
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

structure ExpandingPair (M : Module.End ℝ X) where
  x : X
  y : X
  a : ℝ
  b : ℝ
  nonzero : x ≠ 0 ∨ y ≠ 0
  first : M x = a • x - b • y
  second : M y = b • x + a • y
  expands : 1 < a^2+b^2

def ExpandingPair.gain {M : Module.End ℝ X} (p : ExpandingPair M) : ℝ := Real.sqrt (p.a^2+p.b^2)

theorem ExpandingPair.gain_gt_one {M : Module.End ℝ X} (p : ExpandingPair M) : 1 < p.gain := by
  unfold ExpandingPair.gain
  apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr
  simpa using p.expands

theorem ExpandingPair.test_pair_energy {M : Module.End ℝ X} (p : ExpandingPair M)
    (L : X →ₗ[ℝ] ℝ) (n : ℕ) :
    (L ((M^n) p.x))^2 + (L ((M^n) p.y))^2 =
      (p.a^2+p.b^2)^n*((L p.x)^2+(L p.y)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change (L ((M^n) (M p.x)))^2+(L ((M^n) (M p.y)))^2 = _
    rw [p.first,p.second]
    simp only [map_add,map_sub,map_smul,smul_eq_mul]
    rw [pow_succ]
    linear_combination (p.a^2+p.b^2)*ih

/-- A real scalar test which sees one of the two fields sees exponential
pair energy. This is an exact identity, prior to dual norm conversion. -/
theorem ExpandingPair.test_pair_growth {M : Module.End ℝ X} (p : ExpandingPair M)
    (L : X →ₗ[ℝ] ℝ) (hL : (L p.x)^2+(L p.y)^2 > 0) (n : ℕ) :
    let c := Real.sqrt ((L p.x)^2+(L p.y)^2)
    c*p.gain^n ≤ Real.sqrt ((L ((M^n) p.x))^2+(L ((M^n) p.y))^2) := by
  dsimp only
  rw [p.test_pair_energy L n]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hL.le, ← pow_mul, Nat.mul_comm n 2, pow_mul,
    ExpandingPair.gain, Real.sq_sqrt (by positivity), mul_comm]

/-- Planar trace contradiction on the *complete quotient*. The bridge from
an actual transfer to its full list of complex roots is separate. -/
theorem exists_expanding_of_trace_sum {ι : Type*} [Fintype ι] (eigen : ι → ℂ)
    (htrace : (Fintype.card ι : ℝ) < ∑ i, (eigen i).re) : ∃ i, 1 < ‖eigen i‖ := by
  by_contra hn
  push_neg at hn
  have hsum : (∑ i, (eigen i).re) ≤ ∑ _i : ι, (1:ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact (Complex.re_le_norm (eigen i)).trans (hn i)
  simp at hsum
  linarith

/-- Higher-dimensional determinant contradiction, using the root product,
not a nonnormal row residual as a spectral-distance estimate. -/
theorem exists_expanding_of_shifted_product {ι : Type*} [Fintype ι] (eigen : ι → ℂ) (W : ℝ)
    (hW : 1 < W) (hsmall : ∏ i, ‖(W:ℂ)-eigen i‖ < (W-1)^Fintype.card ι) :
    ∃ i, 1 < ‖eigen i‖ := by
  by_contra hn
  push_neg at hn
  have hfactor (i : ι) : W-1 ≤ ‖(W:ℂ)-eigen i‖ := by
    have h' : ‖(W:ℂ)‖ ≤ ‖(W:ℂ)-eigen i‖+‖eigen i‖ := by
      calc
        _ = ‖((W:ℂ)-eigen i)+eigen i‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < W)] at h'
    linarith [hn i]
  have hp : (∏ _i : ι, (W-1)) ≤ ∏ i, ‖(W:ℂ)-eigen i‖ :=
    Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr hW.le) (fun i _ => hfactor i)
  simp at hp
  linarith
end RitzPk
