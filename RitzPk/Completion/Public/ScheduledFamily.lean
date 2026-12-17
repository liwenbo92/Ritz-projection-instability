import RitzPk.Completion.Geometry.Approximation

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter MeasureTheory Metric
open RitzMain.Analysis.ScaleSelection
open scoped Topology Distributions ENNReal BigOperators
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- One actual family without a grading or a linear-log field. Those
properties are added only by the branches which prove them. -/
structure ScheduledFamily (Ω : TopologicalSpace.Opens (E d)) (k : ℕ)
    (hd : 2 ≤ d) (C : StructuralConstants d Ω) where
  stage : ℕ → PhysicalStage d k
  inside : ∀ j, (stage j).trial.D ≤ Ω
  source : ∀ j, TestFunction (stage j).trial.D ℝ ⊤
  support : ∀ j, tsupport (source j : E d → ℝ) ⊆ C.support
  supportInside : ∀ j, C.support ⊆ ((stage j).trial.D : Set (E d))
  unit : ∀ j, (stage j).sourceNorm (source j) = 1
  shape : ∀ j, (stage j).ShapeBound C.shape
  depth : ℕ → ℕ
  depthPositive : ∀ j, 1 ≤ depth j
  growth : ∀ j, C.signal*C.growth^(depth j) ≤ ((stage j).output hd (source j)).toReal
  energy : 3 ≤ d → ∀ j,
    ‖H01_gradient (stage j).trial.D (H01_test _ (source j))‖ ≤
      C.sourceEnergy*(1/2 : ℝ)^(depth j)
  minimumPositive : ∀ j, 0 < (stage j).minimum
  maximumTendsToZero : Tendsto (fun j => (stage j).maximum) atTop (𝓝 0)

namespace ScheduledFamily
variable {k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d Ω}

def output (F : ScheduledFamily Ω k hd C) (j : ℕ) : ℝ :=
  ((F.stage j).output hd (F.source j)).toReal

def logSize (F : ScheduledFamily Ω k hd C) (ell : ℝ) (j : ℕ) : ℝ :=
  logScale ell (F.stage j).minimum

def AllLogPowers (F : ScheduledFamily Ω k hd C) (ell : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → Tendsto (fun j => F.output j/(F.logSize ell j)^p) atTop atTop

def EveryGrading (F : ScheduledFamily Ω k hd C) : Prop :=
  ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → ∀ᶠ j in atTop,
    Λ*((F.stage j).maximum)^ν ≤ (F.stage j).minimum

def Approximation (F : ScheduledFamily Ω k hd C) : Prop :=
  ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∃ v : (F.stage j).ambientSpace Ω (F.inside j), ‖u-(v : H01 Ω)‖ < ε

def GradientConvergence (F : ScheduledFamily Ω k hd C) : Prop :=
  ∀ u : H01 Ω, Tendsto (fun j => ‖H01_gradient Ω
    (u-(F.stage j).ambientOperator Ω (F.inside j) hd u)‖) atTop (𝓝 0)

theorem energy_in_label (F : ScheduledFamily Ω k hd C) (hd3 : 3 ≤ d)
    (hdepth : ∀ j, j ≤ F.depth j) (j : ℕ) :
    ‖H01_gradient (F.stage j).trial.D (H01_test _ (F.source j))‖ ≤
      C.sourceEnergy*(1/2 : ℝ)^j := by
  apply (F.energy hd3 j).trans
  apply mul_le_mul_of_nonneg_left _ C.sourceEnergy_nonneg
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hdepth j)

theorem gradientConverges_of_approximation (F : ScheduledFamily Ω k hd C)
    (ha : F.Approximation) : F.GradientConvergence := by
  intro u
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha u ε hε)
  refine ⟨N,?_⟩
  intro j hj
  obtain ⟨v,hv⟩ := hN j hj
  letI := (F.stage j).trial.finite
  have hb := innerFiniteTrialRitz_best_approximation
    (F.stage j).trial.D Ω (F.inside j) (F.stage j).trial.V hd
    (F.stage j).trial.bounded u v
  have h := hb.trans_lt ((Geometry.gradient_le_graph_norm Ω (u-(v : H01 Ω))).trans_lt hv)
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using! h

end ScheduledFamily

end RitzPk.Completion.Public
