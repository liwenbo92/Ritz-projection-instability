import RitzPk.Response.ActionComparison
import RitzPk.Response.RealEigenpair

/-!
# Spectral gain versus the source energy

The same fixed response controls all children. Weighted Cauchy-Schwarz
for its quadratic form and the strictly positive bare floor give a strict
upper bound for the squared gain, including on a real two-vector
representation of a nonreal eigenpair.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators

variable {H X ι : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype ι]

namespace ResponseFrame

private theorem weighted_sum_energy (A : RealAction X) (hs : actionSymmetric A)
    (ha : actionPositive A) (w β : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (v : ι → X) (z : X) (hz : z = ∑ i, (w i * β i) • v i) :
    A z z ≤ (∑ i, w i * (β i)^2) * (∑ i, w i * A (v i) (v i)) := by
  have hps := actionPositive_psd _ ha
  by_cases hzero : z = 0
  · rw [hzero,map_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hps _))
  have hp := ha _ hzero
  have he : A z z = ∑ i, w i * β i * A (v i) z := by
    conv_lhs => lhs; rw [hz]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply le_of_mul_le_mul_right _ hp
  rw [← sq,mul_assoc]
  conv_rhs => rhs; rw [Finset.sum_mul]
  conv_lhs => rw [he]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => mul_nonneg (mul_nonneg (hw i) (hps _)) hp.le)
  intro i hi
  calc
    _ = (w i * β i)^2 * (A (v i) z)^2 := mul_pow ..
    _ ≤ (w i * β i)^2 * (A (v i) (v i) * A z z) :=
      mul_le_mul_of_nonneg_left (action_cauchy_sq A hs hps _ _) (sq_nonneg _)
    _ = _ := by ring

omit [FiniteDimensional ℝ X] in
private theorem pair_energy (A : RealAction X) {M : Module.End ℝ X} (p : ExpandingPair M) :
    A (M p.x) (M p.x) + A (M p.y) (M p.y) =
      p.gain^2 * (A p.x p.x + A p.y p.y) := by
  rw [p.first,p.second,ExpandingPair.gain,Real.sq_sqrt (by positivity)]
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul]
  ring

/-- For the actual stationary child transfers the energy budget strictly
exceeds the square of every expanding gain of their weighted sum. -/
theorem gain_sq_lt_weighted_energy (F : ResponseFrame H X ι) (S : F.FixedResponse)
    (β : ι → ℝ)
    (p : ExpandingPair (childSum (F.transfer S) (fun i => F.weight i * β i))) :
    p.gain^2 < ∑ i, F.weight i * (β i)^2 := by
  obtain ⟨θ,_,hθ1,hfloor⟩ := F.fixedFloor_exists S
  let M := childSum (F.transfer S) (fun i => F.weight i * β i)
  let E := ∑ i, F.weight i * (β i)^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => mul_nonneg (F.weightNonneg i) (sq_nonneg _)
  have hb (x : X) : S.S (M x) (M x) ≤ E * θ * S.S x x := by
    have hm : M x = ∑ i, (F.weight i * β i) • F.transfer S i x := by
      simp only [M,childSum,LinearMap.sum_apply,LinearMap.smul_apply]
    apply (weighted_sum_energy S.S S.symm (F.fixed_positive S) _ β F.weightNonneg
      (fun i => F.transfer S i x) (M x) hm).trans
    rw [mul_assoc E]
    exact mul_le_mul_of_nonneg_left (F.fixed_child_contraction S θ hfloor x) hE
  have hpos : 0 < S.S p.x p.x + S.S p.y p.y := by
    rcases p.nonzero with hx | hy
    · exact add_pos_of_pos_of_nonneg (F.fixed_positive S _ hx) (S.psd _)
    · exact add_pos_of_nonneg_of_pos (S.psd _) (F.fixed_positive S _ hy)
  have hu : p.gain^2 ≤ E * θ := by
    apply le_of_mul_le_mul_right _ hpos
    rw [← pair_energy S.S p,mul_add]
    exact add_le_add (hb _) (hb _)
  have hE' : 0 < E := by
    rcases hE.eq_or_lt with h | h
    · rw [← h,zero_mul] at hu
      exact False.elim ((not_lt_of_ge hu) (sq_pos_of_pos (zero_lt_one.trans p.gain_gt_one)))
    exact h
  exact hu.trans_lt (mul_lt_of_lt_one_right hE' hθ1)

end ResponseFrame
end RitzPk
