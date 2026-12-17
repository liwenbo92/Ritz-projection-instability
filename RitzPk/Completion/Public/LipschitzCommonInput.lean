import RitzPk.Completion.Inputs.FixedRealizationCatalogueProducer
import RitzPk.Completion.Public.OneSidedRealization

/-!
# The fixed realization and its common physical input
The mesh precedes the accuracy request. A single continuous input
is chosen before the degree. This argument supplies no polynomial
boundary approximation or extra boundary localization.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs Set MeasureTheory Filter
open scoped Topology ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {k : ℕ}

/-- The exact source I03 quantifier boundary. The realization and energy
request precede U. For each later degree, the structural constants precede
grading. All returned families retain that same prescribed realization,
full reference refinement, and H01 approximation/convergence. -/
def FixedRealizationCommonInput (R : FixedRealization Ω) (hd : 2 ≤ d)
    (ell ε : ℝ) : Prop :=
  ∃ U : CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
    ∃ C : StructuralConstants d Ω, tsupport U.value ⊆ C.support ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        FixedInputGrowth F U.u ∧ Nonempty (FixedFamilyExtras R k hd C ell Λ ν F)

theorem fixed_realization_input_catalogue
    (hd3 : 3 ≤ d) (R : FixedRealization Ω) (hne : (Ω : Set (E d)).Nonempty)
    (ell ε : ℝ) (hell : 0 < ell) (hε : 0 < ε) :
    FixedRealizationCommonInput R (by omega) ell ε := by
  exact fixedRealizationCommonInput_producer hd3 R ell ε hell hε

theorem I03 (hd3 : 3 ≤ d) (R : FixedRealization Ω)
    (hne : (Ω : Set (E d)).Nonempty) (ell ε : ℝ)
    (hell : 0 < ell) (hε : 0 < ε) :
    FixedRealizationCommonInput R (by omega) ell ε :=
  fixed_realization_input_catalogue hd3 R hne ell ε hell hε

theorem oneSided_common_input (hd3 : 3 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ R : FixedRealization Ω, ∀ ell ε : ℝ, 0 < ell → 0 < ε →
      FixedRealizationCommonInput R (by omega) ell ε := by
  obtain ⟨R⟩ := oneSided_realization (by omega) Ω hΩ hne hLip
  exact ⟨R,fun ell ε hell hε => I03 hd3 R hne ell ε hell hε⟩

end RitzPk.Completion.Public
