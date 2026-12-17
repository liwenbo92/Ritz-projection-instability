import RitzPk.Completion.Inputs.BaireSpace
import RitzMain.Realization.SameSequenceAsymptotics
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter
open scoped ENNReal Topology Distributions

namespace BaireInput
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Use Mathlib's existing bounded-continuous realization of a test
function, together with the project's original actual H01 test map. -/
def ofTest (φ : TestFunction Ω ℝ ⊤) : BaireInput Ω :=
  ⟨(H01_test Ω φ, (φ : BoundedContinuousFunction (E d) ℝ)), by
    constructor
    · exact testPairLinear_value_ae Ω φ
    · intro x hx
      change φ x = 0
      by_contra hz
      exact hx (φ.tsupport_subset (subset_closure hz))⟩

@[simp] theorem ofTest_sobolev (φ : TestFunction Ω ℝ ⊤) :
    (ofTest φ).sobolev = H01_test Ω φ := rfl

@[simp] theorem ofTest_representative (φ : TestFunction Ω ℝ ⊤) (x : E d) :
    (ofTest φ).representative x = φ x := rfl

@[simp] theorem sobolev_smul (a : ℝ) (w : BaireInput Ω) :
    (a • w).sobolev = a • w.sobolev := rfl

@[simp] theorem representative_smul (a : ℝ) (w : BaireInput Ω) :
    (a • w).representative = a • w.representative := rfl

theorem norm_eq_max (w : BaireInput Ω) :
    ‖w‖ = max ‖w.sobolev‖ ‖w.representative‖ := rfl

theorem physicalSup_ofTest (φ : TestFunction Ω ℝ ⊤) :
    physicalEssentialSup Ω (ofTest φ).sobolev =
      eLpNorm (φ : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) := by
  apply eLpNorm_congr_ae
  exact ae_restrict_of_ae (testPairLinear_value_ae Ω φ)

/-- Equality of the continuous representatives also determines the
Sobolev component, by uniqueness of the actual weak gradient. -/
theorem representative_injective :
    Function.Injective (representative (Ω := Ω)) := by
  intro u v huv
  apply Subtype.ext
  apply Prod.ext
  · apply H01_value_injective Ω
    apply Lp.ext
    filter_upwards [u.represents, v.represents] with x hu hv
    exact hu.trans ((congrArg (fun f : BoundedContinuousFunction (E d) ℝ => f x) huv).trans hv.symm)
  · exact huv

theorem representative_norm_pos {w : BaireInput Ω} (hw : w ≠ 0) :
    0 < ‖w.representative‖ := by
  apply norm_pos_iff.mpr
  intro hz
  apply hw
  apply representative_injective
  exact hz

/-- This bound uses both hypotheses. A uniform essential bound alone
would not give bounded vectors in this Banach space. -/
theorem ofTest_norm_bound (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : TestFunction Ω ℝ ⊤) (M : ℝ), 0 ≤ M →
      eLpNorm (φ : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) ≤ ENNReal.ofReal M →
      ‖H01_gradient Ω (H01_test Ω φ)‖ ≤ M → ‖ofTest φ‖ ≤ C*M := by
  obtain ⟨K, hK, hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω hΩ
  refine ⟨K+1, by linarith, ?_⟩
  intro φ M hM hsup hgrad
  have hrep : ‖(ofTest φ).representative‖ ≤ M := by
    rw [← physicalSup_ofTest φ, physicalSup_eq] at hsup
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hM] using h
  have hsob : ‖(ofTest φ).sobolev‖ ≤ K*M :=
    (hbound (H01_test Ω φ)).2.trans (mul_le_mul_of_nonneg_left hgrad hK.le)
  rw [norm_eq_max]
  apply max_le <;> nlinarith

theorem exists_ne_zero (hne : (Ω : Set (E d)).Nonempty) :
    ∃ w : BaireInput Ω, w ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let b : ContDiffBump x := ⟨r/4, r/2, by linarith, by linarith⟩
  have hb : tsupport (b : E d → ℝ) ⊆ (Ω : Set (E d)) := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show r/2 < r by linarith)).trans hball
  let φ : TestFunction Ω ℝ ⊤ := ⟨b, b.contDiff, b.hasCompactSupport, hb⟩
  refine ⟨ofTest φ, ?_⟩
  intro hz
  have hv : (ofTest φ).representative x = 0 := by
    rw [hz]
    rfl
  have hvalue : (ofTest φ).representative x = 1 := by
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; linarith))
  linarith

def normalize (w : BaireInput Ω) : BaireInput Ω := ‖w.representative‖⁻¹ • w

theorem normalize_unit (w : BaireInput Ω) (hw : w ≠ 0) :
    physicalEssentialSup Ω w.normalize.sobolev = 1 := by
  have hp := representative_norm_pos hw
  rw [physicalSup_eq]
  change ENNReal.ofReal ‖‖w.representative‖⁻¹ • w.representative‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]

end BaireInput

end RitzPk.Completion.Inputs
