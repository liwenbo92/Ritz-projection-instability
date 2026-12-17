import RitzPk.FamilyRates

/-! Fixed inputs without a pointwise gradient-growth assumption.
The geometric and energy conditions are imposed only on the physical
family. In particular the choice of coefficients comes last. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Completion.Inputs Completion.Public
open scoped Topology Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (F : DisjointPhysicalFamily Ω k) (hd : 2 ≤ d)

structure FamilyBasicRates : Prop where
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

theorem fixedFamilyBasicRates : FamilyBasicRates F hd := by
  have hseries (a : ℕ → ℝ) (ha : ∀ j : ℕ, 0 ≤ a j ∧ a j ≤ 1) (h0 : a 0 = 1) :
      ∃ U : GluedInputResult F a hd, FamilySeries F a U.u U.value :=
    ⟨glue_on_chosen_family F hd a ha 0 h0,familySeries F a hd ha h0⟩
  refine ⟨hseries,?_,?_⟩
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

end RitzPk
