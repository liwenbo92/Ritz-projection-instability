import RitzPk.Completion.Core.FinitePerturbedResponse
import RitzPk.Interface.FiniteEvaluationBounds

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open scoped BigOperators

namespace OrdinaryLiftRate
variable {H X I : Type*} [AddCommGroup H] [Module ℝ H]
  [FiniteDimensional ℝ H] [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X] [Fintype I]
variable (F : ResponseFrame H X I) (S : F.FixedResponse)

theorem cap_quadratic_error (θ c : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : 1 ≤ c) (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x)
    (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    (hdom : ∀ x, C x x ≤ c*S.S x x) (n : ℕ) (x : X) :
    |((F.responseIter C hC n).val-S.S) x x| ≤ c*θ^n*S.S x x := by
  have h := F.responseIter_bracket S θ c hθ hθ1 hc hfloor C hC hs hdom n x
  have hp := mul_nonneg (pow_nonneg hθ n) (S.psd x)
  change |(F.responseIter C hC n).val x x-S.S x x| ≤ _
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hc) hp]

theorem loaded_quadratic_error (A : RealAction X) (e D : ℝ) (he : 0 ≤ e)
    (hA : ∀ x, |(A-S.S) x x| ≤ e*S.S x x)
    (hD : ∀ u, F.childAction S.S u u ≤ D*F.bare u u) (u : H) :
    |(F.loaded A-F.loaded S.S) u u| ≤ (e*D)*F.bare u u := by
  have heq : (F.loaded A-F.loaded S.S) u u =
      ∑ i, F.weight i*(A-S.S) (F.child i u) (F.child i u) := by
    change F.loaded A u u-F.loaded S.S u u = _
    rw [F.loaded_apply,F.loaded_apply]
    simp only [LinearMap.sub_apply,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [heq]
  calc
    _ ≤ ∑ i, |F.weight i*(A-S.S) (F.child i u) (F.child i u)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, F.weight i*(e*S.S (F.child i u) (F.child i u)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (F.weightNonneg i)]
      exact mul_le_mul_of_nonneg_left (hA (F.child i u)) (F.weightNonneg i)
    _ = e*F.childAction S.S u u := by
      simp only [ResponseFrame.childAction,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul,pullAction_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ e*(D*F.bare u u) := mul_le_mul_of_nonneg_left (hD u) he
    _ = _ := by ring

theorem lift_sqrt_error_exists (θ c : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : 1 ≤ c) (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x)
    (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    (hdom : ∀ x, C x x ≤ c*S.S x x) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n x,
      Real.sqrt (F.bare
        (F.lift (F.responseIter C hC n).val (F.responseIter C hC n).property x-F.lift S.S S.psd x)
        (F.lift (F.responseIter C hC n).val (F.responseIter C hC n).property x-F.lift S.S S.psd x)) ≤
        K*θ^n*Real.sqrt (S.S x x) := by
  obtain ⟨D,hD,hdomD⟩ := action_domination_exists F.bare (F.childAction S.S) F.bareSymm F.barePos
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hcp : 0 < c := lt_of_lt_of_le zero_lt_one hc
  let K := 6*c*D+1
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [mul_pos hcp hDp]
  refine ⟨K,hK,?_⟩
  intro n x
  let A := F.responseIter C hC n
  let u := F.lift A.val A.property x
  let v := F.lift S.S S.psd x
  let e := (c*θ^n)*D
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hquad (w : H) : |(F.loaded A.val-F.loaded S.S) w w| ≤ e*F.bare w w :=
    loaded_quadratic_error F S A.val (c*θ^n) D (by positivity)
      (cap_quadratic_error F S θ c hθ hθ1 hc hfloor C hC hs hdom n) hdomD w
  have hdiffsym : actionSymmetric (F.loaded A.val-F.loaded S.S) := by
    intro s t
    change F.loaded A.val s t-F.loaded S.S s t = F.loaded A.val t s-F.loaded S.S t s
    rw [F.loaded_symm A.val (F.responseIter_symm C hC hs n) s t,F.loaded_symm S.S S.symm s t]
  have hmix (s t : H) : |(F.loaded A.val-F.loaded S.S) s t| ≤
      (3*e)*Real.sqrt (F.bare s s)*Real.sqrt (F.bare t t) :=
    relativeAction_mixed_bound F.bare (F.loaded A.val-F.loaded S.S) F.bareSymm
      (actionPositive_psd _ F.barePos) hdiffsym e he
      (fun w => (abs_le.mp (hquad w)).1) (fun w => (abs_le.mp (hquad w)).2) s t
  have hcoercive (w : H) : (1/2:ℝ)*F.bare w w ≤ F.loaded A.val w w := by
    have hp := actionPositive_psd _ F.barePos w
    linarith [F.loaded_ge_bare A.val A.property w]
  have href : F.bare v v ≤ S.S x x := by
    have h := F.loaded_ge_bare S.S S.psd v
    change F.bare v v ≤ F.response S.S S.psd x x at h
    rwa [S.fixed] at h
  have hsq := FinitePerturbedResponse.minimizer_bare_difference F.bare
    (F.loaded A.val) (F.loaded S.S) (actionPositive_psd _ F.barePos)
    (F.loaded_symm A.val (F.responseIter_symm C hC hs n))
    (actionPositive_psd _ (F.loaded_positive A.val A.property))
    (F.loaded_symm S.S S.symm) (actionPositive_psd _ (F.loaded_positive S.S S.psd))
    F.root x u v (F.lift_minimizes A.val (F.responseIter_symm C hC hs n) A.property x)
    (F.lift_minimizes S.S S.symm S.psd x) (3*e) (S.S x x)
    (by positivity) (S.psd x) hcoercive hmix href
  have hb : 0 ≤ F.bare (u-v) (u-v) := actionPositive_psd _ F.barePos _
  have hbound : Real.sqrt (F.bare (u-v) (u-v)) ≤ (6*c*D)*θ^n*Real.sqrt (S.S x x) := by
    have hsqrt := Real.sq_sqrt hb
    have henergy := Real.sq_sqrt (S.psd x)
    have hp : 0 ≤ (6*c*D)*θ^n*Real.sqrt (S.S x x) := by positivity
    have heq : ((6*c*D)*θ^n*Real.sqrt (S.S x x))^2 = 4*(3*e)^2*S.S x x := by
      rw [mul_pow,mul_pow,henergy]
      dsimp [e]
      ring
    rw [← heq] at hsq
    nlinarith [Real.sqrt_nonneg (F.bare (u-v) (u-v))]
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hθ n)
  dsimp [K]
  linarith

end OrdinaryLiftRate
end RitzPk.Completion
