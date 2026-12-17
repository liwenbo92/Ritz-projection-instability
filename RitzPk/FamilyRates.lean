import RitzPk.FamilyRatesSeries
import RitzPk.FamilyRatesPowers
import RitzPk.Completion.Public.FixedInputs

/-!
# Bounded, continuous and Hölder data on the same physical family

All outputs use the supplied stage j itself. Only the separately labeled
even-index consequence of the continuous result passes to a subsequence.
The family and its Lipschitz base precede the Hölder exponent.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Completion.Inputs Completion.Public
open scoped Topology Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (F : DisjointPhysicalFamily Ω k) (A : ℝ) (hd : 2 ≤ d)

/-- Actual essential supremum of the ambient Ritz output. Its finiteness
for each witness is part of GluedInputResult. -/
def familyOutput (u : H01 Ω) (j : ℕ) : ℝ :=
  (physicalEssentialSup Ω ((F.stage j).ambientOperator Ω (F.inner j) hd u)).toReal

/-- Every witness retains the original Dirichlet series, its actual
energy, the supported pairing, and the sharp uniform bound CE / sqrt 3.
At the first positive generation the coefficient is exactly one. -/
structure FamilyRates : Prop where
  base : 1 < A
  gate : F.γ^2 < A
  lip : ∃ L : ℝ, 0 < L ∧ ∀ j x y, |F.source j x - F.source j y| ≤ L * A^(j+1) * dist x y
  threshold : 0 < Real.log F.γ / Real.log A ∧ Real.log F.γ / Real.log A < 1/2
  half : 0 < halfExponent F.γ A ∧ halfExponent F.γ A < 1/4 ∧
    halfExponent F.γ A < Real.log F.γ / Real.log A
  arbitrary : ∀ a : ℕ → ℝ, (∀ j : ℕ, 0 ≤ a j ∧ a j ≤ 1) → a 0 = 1 →
    ∃ U : GluedInputResult F a hd, FamilySeries F a U.u U.value
  bounded : ∃ U : GluedInputResult F (fun _ => 1) hd,
    FamilySeries F (fun _ => 1) U.u U.value ∧
    ∀ j : ℕ, (F.c/F.reaction) * F.γ^(j+1) ≤ familyOutput F hd U.u j
  continuous : ∃ U : GluedInputResult F continuousCoefficient hd,
    FamilySeries F continuousCoefficient U.u U.value ∧ Continuous U.value ∧
    (∀ j : ℕ, (F.c/F.reaction) * F.γ^(j+1) / (j+1:ℝ) ≤ familyOutput F hd U.u j) ∧
    (∀ b : ℝ, 1 < b → b < F.γ → ∀ j : ℕ,
      (F.c/F.reaction) * (F.γ/b-1) * b^(j+1) ≤ familyOutput F hd U.u j) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c * F.γ^(j+1) ≤ familyOutput F hd U.u (evenStage j))
  holder : ∀ α : ℝ, 0 < α → α < Real.log F.γ / Real.log A →
    ∃ U : GluedInputResult F (holderCoefficient A α) hd,
      FamilySeries F (holderCoefficient A α) U.u U.value ∧
      Continuous U.value ∧ HolderBound U.value α ∧ 1 < F.γ * A^(-α) ∧
      (∀ L : ℝ, 0 < L →
        (∀ j x y, |F.source j x - F.source j y| ≤ L * A^(j+1) * dist x y) →
        ∀ x y, |U.value x - U.value y| ≤ (L*A)^α * dist x y ^ α) ∧
      ∀ j : ℕ, (F.c/F.reaction) * A^α * (F.γ * A^(-α))^(j+1) ≤ familyOutput F hd U.u j
  halfHolder : ∃ U : GluedInputResult F (fun j : ℕ => F.γ ^ (-(j:ℝ)/2)) hd,
    FamilySeries F (fun j : ℕ => F.γ ^ (-(j:ℝ)/2)) U.u U.value ∧
    Continuous U.value ∧ HolderBound U.value (halfExponent F.γ A) ∧
    1 < F.γ ^ ((1:ℝ)/2) ∧
    ∀ j : ℕ, (F.c/F.reaction) * F.γ ^ (((j:ℝ)+2)/2) ≤ familyOutput F hd U.u j

/-- The hypotheses concern the actual family before a coefficient
sequence is chosen. This conditional result also applies in dimension
two if all the energy and separation fields are supplied. -/
theorem fixedFamilyRates (hA : 1 < A) (hgate : F.γ^2 < A)
    (hLip : ∃ L : ℝ, 0 < L ∧ ∀ j x y,
      |F.source j x - F.source j y| ≤ L * A^(j+1) * dist x y) :
    FamilyRates F A hd := by
  obtain ⟨ht,hh⟩ := familyThreshold F.γ_gt_one hA hgate
  have hseries (a : ℕ → ℝ) (ha : ∀ j : ℕ, 0 ≤ a j ∧ a j ≤ 1) (h0 : a 0 = 1) :
      ∃ U : GluedInputResult F a hd, FamilySeries F a U.u U.value :=
    ⟨glue_on_chosen_family F hd a ha 0 h0,familySeries F a hd ha h0⟩
  refine ⟨hA,hgate,hLip,ht,hh,hseries,?_,?_,?_,?_⟩
  · obtain ⟨U,hU⟩ := hseries (fun _ => 1) (by intro j; norm_num) rfl
    refine ⟨U,hU,?_⟩
    intro j
    have h := U.stageGrowth j
    rw [one_mul] at h
    rw [div_mul_eq_mul_div]
    exact h
  · obtain ⟨U,hU⟩ := hseries continuousCoefficient continuousCoefficient_range
      (by norm_num [continuousCoefficient])
    refine ⟨U,hU,hU.continuous continuousCoefficient_tendsto,?_,?_,?_⟩
    · rw [U.u_eq_series]
      exact continuous_input_same_index_growth F hd
    · rw [U.u_eq_series]
      exact continuous_smaller_base F hd
    · rw [U.u_eq_series]
      exact continuous_even_original_base F hd
  · intro α hα hα'
    have hα1 : α ≤ 1 := (hα'.trans ht.2).le.trans (by norm_num)
    obtain ⟨U,hU⟩ := hseries (holderCoefficient A α) (holderCoefficient_range A α hA hα)
      (by simp [holderCoefficient])
    have hreg (L : ℝ) (hL : 0 < L)
        (hl : ∀ j x y, |F.source j x - F.source j y| ≤ L * A^(j+1) * dist x y) :
        ∀ x y, |U.value x - U.value y| ≤ (L*A)^α * dist x y ^ α := by
      rw [U.value_eq_series]
      exact familyHolder F A α L hA hα hα1 hL hl
    obtain ⟨L,hL,hl⟩ := hLip
    refine ⟨U,hU,hU.continuous (holderCoefficient_tendsto A α hA hα),
      ⟨(L*A)^α,Real.rpow_nonneg (mul_pos hL (zero_lt_one.trans hA)).le _,hreg L hL hl⟩,
      holder_growth_base F.γ A α F.γ_gt_one hA hα',hreg,?_⟩
    intro j
    rw [U.u_eq_series,familyGrowthFactor hA]
    exact holder_input_same_index_growth F hd A α hA hα j
  · have hcoeff : (fun j : ℕ => F.γ ^ (-(j:ℝ)/2)) =
        holderCoefficient A (halfExponent F.γ A) :=
      funext fun j => (halfCoefficient F.γ_gt_one hA j).symm
    rw [hcoeff]
    obtain ⟨U,hU⟩ := hseries (holderCoefficient A (halfExponent F.γ A))
      (holderCoefficient_range A _ hA hh.1) (by simp [holderCoefficient])
    obtain ⟨L,hL,hl⟩ := hLip
    have hh1 : halfExponent F.γ A ≤ 1 := hh.2.1.le.trans (by norm_num)
    have hg := holder_growth_base F.γ A _ F.γ_gt_one hA hh.2.2
    rw [halfGain F.γ_gt_one hA] at hg
    refine ⟨U,hU,hU.continuous (holderCoefficient_tendsto A _ hA hh.1),?_,hg,?_⟩
    · rw [U.value_eq_series]
      exact ⟨(L*A)^(halfExponent F.γ A),Real.rpow_nonneg (mul_pos hL (zero_lt_one.trans hA)).le _,
        familyHolder F A _ L hA hh.1 hh1 hL hl⟩
    · intro j
      rw [U.u_eq_series,← halfGrowthFactor F.γ_gt_one hA]
      exact holder_input_same_index_growth F hd A _ hA hh.1 j

end RitzPk
