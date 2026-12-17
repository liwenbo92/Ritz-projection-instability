import RitzPk.LocalizedSeries
import RitzPk.CanonicalRate
import RitzPk.Completion.Core.PersistentFixedClock

/-!
# First generation and structural data on graded families

When the series is indexed from zero, its j-th source is generation
J = j + 1. In particular the very first mesh must be graded too.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set
open Completion Completion.Public
open scoped Classical Topology Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {M : ℕ → MappedMesh Ω} {Λ ν ell : ℝ}

/-- Raw source and reaction constants as well as the seed itself can be
specified before the grading. Outer radii are relative to the dyadic level. -/
structure SourcePlan (d k : ℕ) where
  seed : EnclosedSeed d k
  degree : 0 < k
  catalogue : seed.CanonicalInputs degree
  rate : seed.SourceRate degree catalogue
  lower : ℝ
  upper : ℝ

structure EveryGrade (M : ℕ → MappedMesh Ω) (Λ ν : ℝ) : Prop where
  positive : ∀ j, 0 < (M j).minDiameter
  grading : ∀ j, Λ*(M j).maxDiameter^ν ≤ (M j).minDiameter

theorem everyGrade_of_clock {s : ℕ} {D : Completion.PersistentFixed.Constants Ω}
    (W : Completion.PersistentFixed.Clock D Λ ν s) (hΛ : 0 < Λ) (hν : 1 < ν)
    (hmin : ∀ j, D.a * dyadic (W.level j) * D.rho^j ≤ (M j).minDiameter)
    (hmax : ∀ j, (M j).maxDiameter ≤ D.b * dyadic (W.level j)) : EveryGrade M Λ ν := by
  have hp (j : ℕ) : 0 < (M j).minDiameter :=
    (mul_pos (mul_pos D.a_pos (dyadic_pos _)) (pow_pos D.rho_pos _)).trans_le (hmin j)
  refine ⟨hp,?_⟩
  intro j
  have he : (selectedScale D.a D.b D.rho Λ ν W.admissibleStart j : ℝ)*(ν-1) ≤
      (W.level j : ℝ)*(ν-1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast W.threshold j) (by linarith)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
  have hg := (selectedScale_ratio_envelope D.a_pos D.b_pos D.rho_pos hΛ hν
    W.admissibleStart j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (div_nonneg D.a_pos.le (Real.rpow_nonneg D.b_pos.le _)))
      (pow_nonneg D.rho_pos.le _))
  have ho := (M j).minDiameter_le_maxDiameter
  have hg' := hg.trans (diameter_ratio_envelope ν _ j D.a_pos D.b_pos D.rho_pos hν ho
    (hmin j) (hmax j))
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ((hp j).trans_le ho) ν)).mp hg'

namespace Completion.PersistentFixed.Clock
variable {s : ℕ} {D : Constants Ω}

/-- Increase the first level, keeping the slope. This permits an
affine clock with a nonnegative intercept in the positive index J. -/
def delayed (W : Clock D Λ ν s) : Clock D Λ ν s where
  admissibleStart := W.admissibleStart
  offset := W.offset + W.slope
  slope := W.slope
  requestedStart := W.requestedStart
  offset_ready := W.offset_ready.trans (Nat.le_add_right _ _)
  slope_ge_two := W.slope_ge_two
  small := W.small
  threshold j := (W.threshold j).trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  energyBudget j := (mul_le_mul_of_nonneg_right
    (dyadic_le_of_le (Nat.add_le_add_right (Nat.le_add_right _ _) _))
    (pow_nonneg D.beta_nonneg _)).trans (W.energyBudget j)

theorem delayed_level (W : Clock D Λ ν s) (j : ℕ) :
    W.delayed.level j = W.offset + W.slope*(j+1) := by
  change W.offset + W.slope + W.slope*j = _
  ring

end Completion.PersistentFixed.Clock

structure GenerationEstimates (hd : 2 ≤ d) (M : ℕ → MappedMesh Ω)
    (W : ℕ → TestFunction Ω ℝ ⊤) (ell Λ ν c γ B : ℝ) (k : ℕ) : Prop where
  allLevels : EveryGrade M Λ ν
  logs : ∃ L : ℝ, 0 < L ∧ ∀ j,
    1 + |Real.log ((M j).minDiameter / ell)| ≤ L * (1+((j:ℝ)+1))
  output : ∀ j, c*γ^(j+1) ≤
    (physicalEssentialSup Ω (mappedRitz hd k (M j) (H01_test Ω (W j)))).toReal
  energy : ∀ j, ‖H01_gradient Ω (H01_test Ω (W j))‖ ≤ B*(1/2:ℝ)^(j+1)

theorem LocalizedSeries.generations {c γ R B : ℝ} {K : Set (E d)}
    (P : LocalizedSeries M k K c γ R B)
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (h : MappedSequence F M (fun j => (P.cert j).input)) (ha : EveryGrade M Λ ν) :
    GenerationEstimates hd M (fun j => (P.cert j).input) ell Λ ν (c/R) γ B k := by
  refine ⟨ha,?_,?_,P.energy⟩
  · let a := 1 + |Real.log ((M 0).minDiameter / ell)|
    have hA : F.logConstant ≤ max F.logConstant a := le_max_left _ _
    have hp := F.logConstant_pos.trans_le hA
    refine ⟨_,hp,?_⟩
    intro j
    by_cases hj : j = 0
    · subst j
      exact (le_max_right F.logConstant a).trans (le_mul_of_one_le_right hp.le (by norm_num))
    exact (h.logBound j (by omega)).trans (mul_le_mul hA (by linarith) (by positivity) hp.le)
  · intro j
    rw [div_mul_eq_mul_div]
    exact ((P.cert j).output_bound hd P.reaction_pos).2

end RitzPk
