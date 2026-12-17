import RitzPk.Completion.Public.ScheduledFamily

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {hd : 2 ≤ d} {C : StructuralConstants d Ω}

namespace ScheduledFamily

/-- Actual graph-norm convergence in the fixed ambient H01 space.
This is separate from gradient convergence on an unbounded ambient set. -/
def H01Converges (F : ScheduledFamily Ω k hd C) : Prop :=
  ∀ u : H01 Ω, Tendsto (fun j =>
    ‖u - (F.stage j).ambientOperator Ω (F.inside j) hd u‖) atTop (𝓝 0)

theorem H01Converges_of_gradientConverges
    (F : ScheduledFamily Ω k hd C)
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hg : F.GradientConvergence) : F.H01Converges := by
  obtain ⟨K, _hK, hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω hΩ
  intro u
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun j => (hbound (u - (F.stage j).ambientOperator Ω (F.inside j) hd u)).2)
  simpa only [mul_zero] using (hg u).const_mul K

theorem H01Converges_of_approximation
    (F : ScheduledFamily Ω k hd C)
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (ha : F.Approximation) : F.H01Converges :=
  F.H01Converges_of_gradientConverges hΩ
    (F.gradientConverges_of_approximation ha)

/-- All real exponents on the already selected family. In particular,
negative powers do not cause another family or another grading clock. -/
theorem all_real_log_powers (F : ScheduledFamily Ω k hd C)
    (ell : ℝ) (h : F.AllLogPowers ell) (p : ℝ) :
    Tendsto (fun j => F.output j / (F.logSize ell j)^p) atTop atTop := by
  by_cases hp : 0 ≤ p
  · exact h p hp
  have hbase : Tendsto F.output atTop atTop := by
    simpa only [Real.rpow_zero, div_one] using h 0 (by norm_num)
  apply tendsto_atTop_mono' atTop (Eventually.of_forall ?_) hbase
  intro j
  have hlog : 1 ≤ F.logSize ell j := logScale_ge_one ell (F.stage j).minimum
  have hpos : 0 < (F.logSize ell j)^p :=
    Real.rpow_pos_of_pos (by linarith) _
  have hpow : (F.logSize ell j)^p ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hlog (le_of_lt (lt_of_not_ge hp))
  have hout : 0 ≤ F.output j := ENNReal.toReal_nonneg
  simpa only [div_one] using div_le_div_of_nonneg_left hout hpos hpow

/-- The eventual comparison threshold is chosen after the family and
real exponent; no simultaneous uniform threshold is asserted. -/
theorem eventually_above_real_log_ratio (F : ScheduledFamily Ω k hd C)
    (ell : ℝ) (h : F.AllLogPowers ell) (p A : ℝ) :
    ∀ᶠ j in atTop, A < F.output j / (F.logSize ell j)^p :=
  (F.all_real_log_powers ell h p).eventually (eventually_gt_atTop A)

end ScheduledFamily
end RitzPk.Completion.Public
