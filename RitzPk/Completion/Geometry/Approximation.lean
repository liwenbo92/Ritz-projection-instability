import RitzPk.Completion.Core.PhysicalFamilies
import RitzPk.Analysis.Refinement
import RitzPk.Analysis.MappedRefinement

/-! Approximation belongs to the actual returned full spaces. These
consumers use genuine approximants; no nesting or density is inferred
from small diameters, shape, or a local insertion interface. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology
variable {d : ℕ}

/-- The one-sided inequality is valid also for unbounded ambient sets;
only its converse needs bounded-domain Poincaré. -/
theorem gradient_le_graph_norm (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω) :
    ‖H01_gradient Ω u‖ ≤ ‖u‖ := by
  change ‖(u : GraphL2 d).2‖ ≤ max ‖(u : GraphL2 d).1‖ ‖(u : GraphL2 d).2‖
  exact le_max_right _ _

variable {k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {sign : SourceSign} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}

theorem gradientConverges_of_H01Approximation
    (F : StrongFamily Ω k hd sign C ell Λ ν) (happrox : F.H01Approximation) :
    F.GradientConverges := by
  intro u
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (happrox u ε hε)
  refine ⟨N, ?_⟩
  intro J hJ
  obtain ⟨v, hv⟩ := hN J hJ
  letI := (F.stage J).trial.finite
  have hb := innerFiniteTrialRitz_best_approximation
    (F.stage J).trial.D Ω (F.inner J) (F.stage J).trial.V hd
    (F.stage J).trial.bounded u v
  have hg := (gradient_le_graph_norm Ω (u - (v : H01 Ω))).trans_lt hv
  have h : ‖H01_gradient Ω
      (u - (F.stage J).ambientOperator Ω (F.inner J) hd u)‖ < ε :=
    hb.trans_lt hg
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using h

theorem H01Converges_of_gradientConverges
    (F : StrongFamily Ω k hd sign C ell Λ ν)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hg : F.GradientConverges) :
    F.H01Converges := by
  obtain ⟨K, hK, hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω hΩ
  intro u
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun J => (hbound (u - (F.stage J).ambientOperator Ω (F.inner J) hd u)).2)
  simpa only [mul_zero] using (hg u).const_mul K

theorem H01Converges_of_H01Approximation
    (F : StrongFamily Ω k hd sign C ell Λ ν)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (happrox : F.H01Approximation) :
    F.H01Converges :=
  H01Converges_of_gradientConverges F hΩ
    (gradientConverges_of_H01Approximation F happrox)

/-- Actual reference restrictions yield literal full-space inclusion on
one fixed physical domain. This is stronger than setwise cell overlap
and does not imply conjugacy of physical isotropic Ritz operators. -/
theorem mapped_full_space_nested (D : TopologicalSpace.Opens (E d)) (k : ℕ)
    (M : ℕ → MappedMesh D)
    (refinement : ∀ n, MappedSubdivision (fun _ : Fin (M n).n => k) (M n).T
      (fun _ : Fin (M (n+1)).n => k) (M (n+1)).T) :
    Monotone (fun n : ℕ => (show Submodule ℝ (H01 D) from ((M n).pkStage k).V)) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (refinement n).fullSpace_le D

/-- A slow diagonal keeps every previously requested approximation
threshold. It adds a schedule; it does not manufacture its input tests. -/
def retainedThreshold (threshold : ℕ → ℕ) (J : ℕ) : ℕ :=
  (Finset.range (J+1)).sup threshold

theorem le_retainedThreshold (threshold : ℕ → ℕ) {i J : ℕ} (hi : i ≤ J) :
    threshold i ≤ retainedThreshold threshold J := by
  apply Finset.le_sup
  exact Finset.mem_range.mpr (by omega)

theorem retainedThreshold_mono (threshold : ℕ → ℕ) : Monotone (retainedThreshold threshold) := by
  intro i j hij
  apply Finset.sup_le
  intro n hn
  apply le_retainedThreshold
  have hni : n < i+1 := Finset.mem_range.mp hn
  omega

theorem all_later_tests_of_retainedThreshold
    (test : ℕ → ℕ → Prop) (threshold schedule : ℕ → ℕ)
    (hvalid : ∀ i n, threshold i ≤ n → test i n)
    (hschedule : ∀ J, retainedThreshold threshold J ≤ schedule J) :
    ∀ i J, i ≤ J → test i (schedule J) := by
  intro i J hi
  exact hvalid i (schedule J) ((le_retainedThreshold threshold hi).trans (hschedule J))

end RitzPk.Completion.Geometry
