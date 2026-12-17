import RitzPk.PositiveFamily
import RitzPk.Completion.Public.ScheduledFamily

/-!
# A positive scheduled family at the unaltered physical depth
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PositiveTests.Buffer
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Completion Completion.Public
open scoped Classical ENNReal Topology Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {C : StructuralConstants d Ω} {hd : 2 ≤ d}

structure Lift (A : Buffer C) (F : ScheduledFamily Ω k hd C) where
  source : ∀ j, TestFunction (F.stage j).trial.D ℝ ⊤
  support : ∀ j, tsupport (source j : E d → ℝ) ⊆ A.constants.support
  inside : ∀ j, A.constants.support ⊆ ((F.stage j).trial.D : Set (E d))
  positive : ∀ j x, 0 ≤ source j x
  unit : ∀ j, (F.stage j).sourceNorm (source j) = 1
  growth : ∀ j, A.constants.signal*A.constants.growth^(F.depth j) ≤
    ((F.stage j).output hd (source j)).toReal
  energyBound : 3 ≤ d → ∀ j, energy (source j) ≤ A.constants.sourceEnergy*(1/2 : ℝ)^(F.depth j)
  retain : ∀ j, F.output j / 5 ≤ ((F.stage j).output hd (source j)).toReal

theorem scheduled (A : Buffer C) (F : ScheduledFamily Ω k hd C)
    (hi : ∀ j, A.constants.support ⊆ ((F.stage j).trial.D : Set (E d))) :
    Nonempty (Lift A F) := by
  choose v hs hn hu he ho hg using fun j =>
    A.lift_stage (F.stage j) hd (F.source j) (F.support j) (F.unit j) (F.depth j)
  exact ⟨⟨v,hs,hi,hn,hu,fun j => hg j (F.growth j),fun h j => he j (F.energy h j),ho⟩⟩

namespace Lift
variable {A : Buffer C} {F : ScheduledFamily Ω k hd C} (P : Lift A F)

def family : ScheduledFamily Ω k hd A.constants where
  stage := F.stage
  inside := F.inside
  source := P.source
  support := P.support
  supportInside := P.inside
  unit := P.unit
  shape := F.shape
  depth := F.depth
  depthPositive := F.depthPositive
  growth := P.growth
  energy := P.energyBound
  minimumPositive := F.minimumPositive
  maximumTendsToZero := F.maximumTendsToZero

theorem allLogPowers {ell : ℝ} (h : F.AllLogPowers ell) :
    P.family.AllLogPowers ell := by
  intro p hp
  apply tendsto_atTop_mono' atTop _ ((h p hp).const_mul_atTop (by norm_num : (0:ℝ) < 1/5))
  filter_upwards with j
  have hpos : 0 < F.logSize ell j :=
    zero_lt_one.trans_le (logScale_ge_one ell (F.stage j).minimum)
  rw [← mul_div_assoc,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (P.retain j)
    (Real.rpow_nonneg hpos.le p)

theorem lower {a x : ℝ} {j : ℕ} (h : a*x ≤ F.output j) :
    (a/5)*x ≤ P.family.output j := by
  apply le_trans _ (P.retain j)
  linarith

end Lift
end RitzPk.PositiveTests.Buffer
