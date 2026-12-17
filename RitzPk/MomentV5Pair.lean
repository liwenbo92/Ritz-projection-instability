import RitzPk.MomentV5Multiplier
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {Ω : TopologicalSpace.Opens V}
open LocalEnergy Completion

open scoped Distributions ContDiff
open InnerProductSpace
variable (hΩ : Bornology.IsBounded (Ω : Set V))

def timesVector {g : V → V} (hg : Continuous g) :
    FunctionL2 2 →L[ℝ] GradientL2 2 :=
  mult hΩ hg (ContinuousLinearMap.lsmul ℝ ℝ (E:=V)).flip

def pair (f : V → ℝ) (g : V → V) (hf : Continuous f) (hg : Continuous g)
    (q : GraphL2 2) : GraphL2 2 :=
  (mult hΩ hf (ContinuousLinearMap.lsmul ℝ ℝ) q.1,
    mult hΩ hf (ContinuousLinearMap.lsmul ℝ ℝ (E:=V)) q.2 + timesVector hΩ hg q.1)

variable {f : V → ℝ} {g : V → V} (hf : Continuous f) (hg : Continuous g)

theorem pair_cont : Continuous (pair hΩ f g hf hg) := by
  unfold pair
  fun_prop

theorem pair_ae (q : GraphL2 2) (hq : q ∈ H01 Ω) :
    (pair hΩ f g hf hg q).1 =ᵐ[volume] (fun x => f x * q.1 x) ∧
    (pair hΩ f g hf hg q).2 =ᵐ[volume] (fun x => f x • q.2 x + q.1 x • g x) := by
  obtain ⟨ha,hb⟩ := H01_zero_outside Ω hq
  refine ⟨mult_ae hΩ hf (ContinuousLinearMap.lsmul ℝ ℝ) q.1 ha,?_⟩
  apply (Lp.coeFn_add _ _).trans
  filter_upwards [mult_ae hΩ hf (ContinuousLinearMap.lsmul ℝ ℝ (E:=V)) q.2 hb,
    mult_ae hΩ hg (ContinuousLinearMap.lsmul ℝ ℝ (E:=V)).flip q.1 ha] with x h1 h2
  exact congrArg₂ (· + ·) h1 h2

end RitzPk.PlanarV5
