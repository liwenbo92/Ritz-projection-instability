import RitzPk.Completion.Core.PhysicalFamilies
import RitzMain.Analysis.LpZeroExtension
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Topology
variable {d : ℕ}

def continuousInputGraph (Ω : TopologicalSpace.Opens (E d)) :
    Submodule ℝ (H01 Ω × BoundedContinuousFunction (E d) ℝ) where
  carrier := {p | (H01_value Ω p.1 : E d → ℝ) =ᵐ[volume] p.2 ∧
    ∀ x, x ∉ (Ω : Set (E d)) → p.2 x = 0}
  zero_mem' := by
    constructor
    · change (H01_value Ω 0 : E d → ℝ) =ᵐ[volume] (fun _ => 0)
      rw [map_zero]
      exact Lp.coeFn_zero ℝ 2 volume
    · intro x hx
      rfl
  add_mem' := by
    intro p q hp hq
    constructor
    · change (H01_value Ω (p.1+q.1) : E d → ℝ) =ᵐ[volume] (p.2+q.2)
      rw [map_add]
      filter_upwards [hp.1, hq.1, Lp.coeFn_add (H01_value Ω p.1) (H01_value Ω q.1)]
        with x hpx hqx hsum
      rw [hsum,Pi.add_apply,hpx,hqx]
      rfl
    · intro x hx
      change p.2 x+q.2 x = 0
      rw [hp.2 x hx, hq.2 x hx, add_zero]
  smul_mem' := by
    intro a p hp
    constructor
    · change (H01_value Ω (a • p.1) : E d → ℝ) =ᵐ[volume] (a • p.2)
      rw [map_smul]
      filter_upwards [hp.1, Lp.coeFn_smul a (H01_value Ω p.1)] with x hpx hsmul
      rw [hsmul,Pi.smul_apply,hpx]
      rfl
    · intro x hx
      change a * p.2 x = 0
      rw [hp.2 x hx, mul_zero]

abbrev BaireInput (Ω : TopologicalSpace.Opens (E d)) := ↥(continuousInputGraph Ω)

namespace BaireInput
variable {Ω : TopologicalSpace.Opens (E d)}

def sobolev (w : BaireInput Ω) : H01 Ω := w.val.1
def representative (w : BaireInput Ω) : BoundedContinuousFunction (E d) ℝ := w.val.2

theorem represents (w : BaireInput Ω) :
    (H01_value Ω w.sobolev : E d → ℝ) =ᵐ[volume] w.representative := w.property.1

theorem zero_outside (w : BaireInput Ω) (x : E d) (hx : x ∉ (Ω : Set (E d))) :
    w.representative x = 0 := w.property.2 x hx

def sobolevLinear (Ω : TopologicalSpace.Opens (E d)) : BaireInput Ω →L[ℝ] H01 Ω :=
  (ContinuousLinearMap.fst ℝ (H01 Ω) (BoundedContinuousFunction (E d) ℝ)).comp
    (continuousInputGraph Ω).subtypeL

/-- The C0 condition is a theorem about the chosen representative and
the ACTUAL open set, including a possibly nonconvex boundary. -/
theorem compact_positive_level (w : BaireInput Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (ε : ℝ) (hε : 0 < ε) :
    IsCompact {x : E d | x ∈ (Ω : Set (E d)) ∧ ε ≤ |w.representative x|} ∧
    {x : E d | ε ≤ |w.representative x|} ⊆ (Ω : Set (E d)) := by
  have hin : {x : E d | ε ≤ |w.representative x|} ⊆ (Ω : Set (E d)) := by
    intro x hx
    by_contra hout
    change ε ≤ |w.representative x| at hx
    rw [w.zero_outside x hout, abs_zero] at hx
    exact (not_le_of_gt hε) hx
  have hclosed : IsClosed {x : E d | ε ≤ |w.representative x|} :=
    isClosed_le continuous_const w.representative.continuous.abs
  have hcompact : IsCompact {x : E d | ε ≤ |w.representative x|} :=
    hΩ.isCompact_closure.of_isClosed_subset hclosed (hin.trans subset_closure)
  refine ⟨?_, hin⟩
  have heq : {x : E d | x ∈ (Ω : Set (E d)) ∧ ε ≤ |w.representative x|} =
      {x : E d | ε ≤ |w.representative x|} := by
    ext x
    exact ⟨And.right, fun hx => ⟨hin hx, hx⟩⟩
  rw [heq]
  exact hcompact

/-- Equality in restricted L² is closed, and pointwise vanishing outside
Ω is an intersection of closed evaluation kernels. The H01 support
theorem recovers equality of the global representatives from these two
conditions. All completeness machinery is supplied by Mathlib. -/
theorem graph_isClosed (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    IsClosed (continuousInputGraph Ω : Set (H01 Ω × BoundedContinuousFunction (E d) ℝ)) := by
  let μ := volume.restrict (Ω : Set (E d))
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_of_lt (hΩ.measure_lt_top (μ := volume)))
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let A : (H01 Ω × BoundedContinuousFunction (E d) ℝ) →L[ℝ] Lp ℝ 2 μ :=
    (restrictL2 (Ω : Set (E d))).comp ((H01_value Ω).comp
      (ContinuousLinearMap.fst ℝ (H01 Ω) (BoundedContinuousFunction (E d) ℝ)))
  let B : (H01 Ω × BoundedContinuousFunction (E d) ℝ) →L[ℝ] Lp ℝ 2 μ :=
    (BoundedContinuousFunction.toLp 2 μ ℝ).comp
      (ContinuousLinearMap.snd ℝ (H01 Ω) (BoundedContinuousFunction (E d) ℝ))
  have heq :
      (continuousInputGraph Ω : Set (H01 Ω × BoundedContinuousFunction (E d) ℝ)) =
      {p | A p = B p} ∩ {p | ∀ x, x ∉ (Ω : Set (E d)) → p.2 x = 0} := by
    ext p
    change ((H01_value Ω p.1 : E d → ℝ) =ᵐ[volume] p.2 ∧
      (∀ x, x ∉ (Ω : Set (E d)) → p.2 x = 0)) ↔
      (A p = B p ∧ (∀ x, x ∉ (Ω : Set (E d)) → p.2 x = 0))
    constructor
    · intro hp
      refine ⟨?_, hp.2⟩
      apply Lp.ext
      filter_upwards [restrictL2_coeFn (Ω : Set (E d)) (H01_value Ω p.1),
        BoundedContinuousFunction.coeFn_toLp 2 μ ℝ p.2,
        ae_restrict_of_ae hp.1] with x hA hB hrep
      exact hA.trans (hrep.trans hB.symm)
    · intro hp
      refine ⟨?_, hp.2⟩
      have hin : (H01_value Ω p.1 : E d → ℝ) =ᵐ[μ] p.2 := by
        filter_upwards [restrictL2_coeFn (Ω : Set (E d)) (H01_value Ω p.1),
          BoundedContinuousFunction.coeFn_toLp 2 μ ℝ p.2] with x hA hB
        have hAB : (A p : E d → ℝ) x = (B p : E d → ℝ) x := by rw [hp.1]
        exact hA.symm.trans (hAB.trans hB)
      have hin' := (ae_restrict_iff' Ω.isOpen.measurableSet).mp hin
      have hout := (H01_zero_outside Ω p.1.property).1
      filter_upwards [hin', hout] with x hx hz
      by_cases hxΩ : x ∈ (Ω : Set (E d))
      · exact hx hxΩ
      · rw [show H01_value Ω p.1 x = 0 from hz hxΩ, hp.2 x hxΩ]
  have hout : IsClosed {p : H01 Ω × BoundedContinuousFunction (E d) ℝ |
      ∀ x, x ∉ (Ω : Set (E d)) → p.2 x = 0} := by
    simp only [setOf_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro hx
    exact isClosed_eq
      ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp continuous_snd)
      continuous_const
  rw [heq]
  exact (isClosed_eq A.continuous B.continuous).inter hout

theorem complete (hΩ : Bornology.IsBounded (Ω : Set (E d))) : CompleteSpace (BaireInput Ω) :=
  (graph_isClosed hΩ).completeSpace_coe

/-- The genuine continuous representative has the same uniform norm as
the physical essential supremum. The global zero-extension identity
reduces this to full-support volume, where a continuous bound holding
almost everywhere holds at every point. -/
theorem physicalSup_eq (w : BaireInput Ω) :
    physicalEssentialSup Ω w.sobolev = ENNReal.ofReal ‖w.representative‖ := by
  unfold physicalEssentialSup
  rw [← H01_value_eLpNorm_eq_restrict Ω w.sobolev ∞,
    eLpNorm_congr_ae w.represents]
  let N := eLpNorm (w.representative : E d → ℝ) ∞ volume
  have hu : N ≤ ENNReal.ofReal ‖w.representative‖ := by
    dsimp [N]
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound
      (Eventually.of_forall w.representative.norm_coe_le_norm)
  have hf : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hb : ∀ᵐ x ∂(volume : Measure (E d)),
      ‖w.representative x‖ ≤ N.toReal := by
    have hN := enorm_ae_le_eLpNormEssSup (w.representative : E d → ℝ) volume
    rw [← eLpNorm_exponent_top] at hN
    filter_upwards [hN] with x hx
    simpa only [N, toReal_enorm] using
      (ENNReal.toReal_le_toReal enorm_ne_top hf).mpr hx
  have hall : ∀ x : E d, ‖w.representative x‖ ≤ N.toReal := by
    intro x
    apply continuous_norm_le_on_closure_of_ae_le_on_open
      (w.representative : E d → ℝ) w.representative.continuous
      isOpen_univ N.toReal
    · filter_upwards [hb] with y hy
      exact fun _ => hy
    · simp
  have hnorm : ‖w.representative‖ ≤ N.toReal :=
    (BoundedContinuousFunction.norm_le ENNReal.toReal_nonneg).mpr hall
  exact le_antisymm hu (by
    apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hf).mp
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hnorm)

theorem continuous (w : BaireInput Ω) : Continuous (w.representative : E d → ℝ) :=
  w.representative.continuous

end BaireInput

end RitzPk.Completion.Inputs
