import RitzPk.Completion.Core.PhysicalFamilies
import RitzMain.Realization.H01SmoothScalarComposition

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Filter
open scoped Distributions Topology

variable {d : ℕ}

theorem allLater_H01Approximation_of_tests
    (Ω : TopologicalSpace.Opens (E d)) (V : ℕ → Submodule ℝ (H01 Ω))
    (htest : ∀ φ : TestFunction Ω ℝ ⊤, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
      ∃ v : V J, ‖H01_test Ω φ-(v : H01 Ω)‖ < ε) :
    ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
      ∃ v : V J, ‖u-(v : H01 Ω)‖ < ε := by
  intro u ε hε
  obtain ⟨φ,hφ⟩ := (mem_H01_iff_test_sequence Ω (u : GraphL2 d)).mp u.property
  have ht := H01_test_tendsto_of_pair Ω φ u hφ
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 ht (ε/2) (half_pos hε)
  have hnear : ‖u-H01_test Ω (φ N)‖ < ε/2 := by
    have hn := hN N le_rfl
    rw [dist_eq_norm,norm_sub_rev] at hn
    exact hn
  filter_upwards [htest (φ N) (ε/2) (half_pos hε)] with J hJ
  obtain ⟨v,hv⟩ := hJ
  refine ⟨v,?_⟩
  calc
    ‖u-(v : H01 Ω)‖ =
        ‖(u-H01_test Ω (φ N))+(H01_test Ω (φ N)-(v : H01 Ω))‖ := by
      congr 1
      abel
    _ ≤ ‖u-H01_test Ω (φ N)‖+‖H01_test Ω (φ N)-(v : H01 Ω)‖ := norm_add_le _ _
    _ < ε := by linarith

/-- The test criterion is equivalent to approximation of every H01
element.  It is an all-later criterion, not a subsequence criterion. -/
theorem allLater_H01Approximation_iff_tests
    (Ω : TopologicalSpace.Opens (E d)) (V : ℕ → Submodule ℝ (H01 Ω)) :
    (∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
      ∃ v : V J, ‖u-(v : H01 Ω)‖ < ε) ↔
    (∀ φ : TestFunction Ω ℝ ⊤, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
      ∃ v : V J, ‖H01_test Ω φ-(v : H01 Ω)‖ < ε) :=
  ⟨fun h φ => h (H01_test Ω φ),allLater_H01Approximation_of_tests Ω V⟩

namespace StrongFamily
variable {k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {sign : SourceSign} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}

theorem H01Approximation_of_tests (F : StrongFamily Ω k hd sign C ell Λ ν)
    (htest : ∀ φ : TestFunction Ω ℝ ⊤, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
      ∃ v : (F.stage J).ambientSpace Ω (F.inner J),
        ‖H01_test Ω φ-(v : H01 Ω)‖ < ε) : F.H01Approximation :=
  allLater_H01Approximation_of_tests Ω
    (fun J => (F.stage J).ambientSpace Ω (F.inner J)) htest

end StrongFamily
end RitzPk.Completion
