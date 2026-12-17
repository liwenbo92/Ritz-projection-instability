import RitzPk.Completion.Public.BandSeries
import RitzPk.Analysis.AmbientPkRitz

/-!
# The identical common input on each actual supplied stage

All catalogue terms have their own open hosts inside the common compact.
Every shifted domain contains all of it. The two H01 series coincide
after isometric inclusion into the relevant label's ambient domain.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal Distributions Topology BigOperators

variable {d : ℕ} {O D A : TopologicalSpace.Opens (E d)}

namespace Inputs.OpenHostSources
variable (S : OpenHostSources O) (hK : S.common ⊆ (D : Set (E d)))

def domainTerm (j : ℕ) : H01 D :=
  H01_inclusion (show S.host j ≤ D from (S.hostCommon j).trans hK)
    (H01_test (S.host j) (S.profile j))

theorem domainTerm_norm (j : ℕ) :
    ‖S.domainTerm hK j‖ = ‖H01_test O (S.source j)‖ := by
  rw [S.source_inclusion] <;> rfl

theorem domainTerm_eq (hD : D ≤ A) (hO : O ≤ A) (j : ℕ) :
    H01_inclusion hD (S.domainTerm hK j) =
      H01_inclusion hO (H01_test O (S.source j)) := by
  rw [S.source_inclusion] <;> rfl

def domainInput (a : ℕ → ℝ) : H01 D :=
  fixedSeries D (S.domainTerm hK) a

/-- The norm budget transfers term by term. Poincare is needed only on
the original bounded locality, independent of the receiving domain. -/
theorem domain_summable (hd : 2 ≤ d) (a e : ℕ → ℝ)
    (ha : ∀ j, |a j| ≤ 1) (he : Summable e)
    (hen : ∀ j, ‖H01_gradient O (H01_test O (S.source j))‖ ≤ e j) :
    Summable (fun j => a j • S.domainTerm hK j) := by
  obtain ⟨K,hKpos,hb⟩ :=
    exists_H01_gradient_norm_equivalence hd S.locality S.localityBounded
  apply Summable.of_norm_bounded (g := fun j => K * e j) (he.mul_left K)
  intro j
  rw [norm_smul,Real.norm_eq_abs,S.domainTerm_norm]
  have hgraph : ‖H01_test O (S.source j)‖ ≤
      K * ‖H01_gradient O (H01_test O (S.source j))‖ := by
    rw [← S.localSource_inclusion j,H01_inclusion_gradient,
      (H01_inclusion S.localityInside).norm_map]
    exact (hb _).2
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans
    (hgraph.trans (mul_le_mul_of_nonneg_left (hen j) hKpos.le))

theorem domainInput_eq (hD : D ≤ A) (hO : O ≤ A) (hd : 2 ≤ d) (a e : ℕ → ℝ)
    (ha : ∀ j, |a j| ≤ 1) (he : Summable e)
    (hen : ∀ j, ‖H01_gradient O (H01_test O (S.source j))‖ ≤ e j) :
    H01_inclusion hD (S.domainInput hK a) = H01_inclusion hO (S.input a) := by
  have hsD := S.domain_summable hK hd a e ha he hen
  have hsO := S.summable hd a e ha he hen
  change (H01_inclusion hD).toContinuousLinearMap (∑' j, a j • S.domainTerm hK j) =
    (H01_inclusion hO).toContinuousLinearMap (∑' j, a j • H01_test O (S.source j))
  rw [ContinuousLinearMap.map_tsum _ hsD,ContinuousLinearMap.map_tsum _ hsO]
  apply tsum_congr
  intro j
  rw [map_smul,map_smul]
  exact congrArg (fun z : H01 A => a j • z) (S.domainTerm_eq hK hD hO j)

end Inputs.OpenHostSources

namespace Public.SuppliedLocalized.BandBanks
open RitzPk.Completion.Inputs
variable {hd : 2 ≤ d} (F : BandBanks O hd) (ε : ℝ) (hε : 0 < ε)

/-- This is the whole series, including all labels and degrees, at every
shifted background. The active insertion need not be selected yet. -/
def shiftedInput (a m : ℕ) : H01 ((F.B a).domain ((F.H a).shift+m)) :=
  (F.sources ε hε).domainInput ((F.H a).available m) (F.coefficient ε hε)

theorem domainInput_eq (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (a m : ℕ)
    (hK : F.G.common ⊆ ((F.B a).domain m : Set (E d))) :
    H01_inclusion ((F.B a).inside m)
      ((F.sources ε hε).domainInput hK (F.coefficient ε hε)) =
      H01_inclusion (F.P a).originalInside (F.commonInput ε hε hd3 hsmall).u := by
  have ha (j : ℕ) : |F.coefficient ε hε j| ≤ 1 := by
    have h : 0 ≤ F.coefficient ε hε j ∧ F.coefficient ε hε j ≤ 1 :=
      levelCoefficient_range _ (retainedLevel_positive (F.cut ε hε)) j
    rw [abs_of_nonneg h.1]
    exact h.2
  exact (F.sources ε hε).domainInput_eq hK
    ((F.B a).inside m) (F.P a).originalInside hd (F.coefficient ε hε)
    (fun j => catalogueNormBudget ε (retainedAddress (F.cut ε hε) j))
    ha (enumeratedCatalogueBudget_summable ε _ (retainedAddress_injective (F.cut ε hε)))
    (F.source_budget ε hε hd3 hsmall)

theorem physicalInput_of_common (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (a m : ℕ)
    (hK : F.G.common ⊆ ((F.B a).domain m : Set (E d))) :
    ∃ u : H01 ((F.B a).domain m),
      H01_inclusion ((F.B a).inside m) u =
        H01_inclusion (F.P a).originalInside (F.commonInput ε hε hd3 hsmall).u :=
  ⟨(F.sources ε hε).domainInput hK (F.coefficient ε hε),
    F.domainInput_eq ε hε hd3 hsmall a m hK⟩

theorem shiftedInput_eq (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (a m : ℕ) :
    H01_inclusion ((F.B a).inside ((F.H a).shift+m)) (F.shiftedInput ε hε a m) =
      H01_inclusion (F.P a).originalInside (F.commonInput ε hε hd3 hsmall).u := by
  exact F.domainInput_eq ε hε hd3 hsmall a _ ((F.H a).available m)

def stageInput (i : ℕ) :
    H01 ((F.B (bandLabel i)).domain (F.stageIndex ε hε i)) :=
  F.shiftedInput ε hε (bandLabel i) (retainedLevel (F.cut ε hε) i)

theorem physicalInput (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (i : ℕ) :
    H01_inclusion ((F.B (bandLabel i)).inside (F.stageIndex ε hε i)) (F.stageInput ε hε i) =
      H01_inclusion (F.P (bandLabel i)).originalInside (F.commonInput ε hε hd3 hsmall).u :=
  F.shiftedInput_eq ε hε hd3 hsmall (bandLabel i) (retainedLevel (F.cut ε hε) i)

theorem stage_value (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (i : ℕ) :
    H01_value _ (F.stageInput ε hε i) =ᵐ[volume] (F.commonInput ε hε hd3 hsmall).value := by
  have h := congrArg (H01_value (F.ambient (bandLabel i))) (F.physicalInput ε hε hd3 hsmall i)
  simp only [H01_inclusion_value] at h
  rw [h]
  exact (F.commonInput ε hε hd3 hsmall).representation

theorem stage_gradient (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (i : ℕ) :
    H01_gradient _ (F.stageInput ε hε i) = H01_gradient O (F.commonInput ε hε hd3 hsmall).u := by
  have h := congrArg (H01_gradient (F.ambient (bandLabel i))) (F.physicalInput ε hε hd3 hsmall i)
  simpa only [H01_inclusion_gradient] using h

theorem stage_unit (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (i : ℕ) :
    physicalEssentialSup _ (F.stageInput ε hε i) = 1 := by
  let a := bandLabel i
  let hD := (F.B a).inside (F.stageIndex ε hε i)
  unfold physicalEssentialSup
  rw [← inclusion_eLpNorm _ _ hD (F.stageInput ε hε i) ∞,
    F.physicalInput ε hε hd3 hsmall i,inclusion_eLpNorm]
  exact (F.commonInput ε hε hd3 hsmall).unit

def stageOutput (i : ℕ) : ℝ≥0∞ :=
  physicalEssentialSup ((F.B (bandLabel i)).domain (F.stageIndex ε hε i))
    (((F.active ε hε i).replacement.mesh.pkStage (bandDegree i)).ritz hd (F.stageInput ε hε i))

theorem stageOutput_eq (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (i : ℕ) :
    F.output ε hε hd3 hsmall i = F.stageOutput ε hε i := by
  let T := (F.active ε hε i).replacement.mesh.pkStage (bandDegree i)
  let a := bandLabel i
  let hD := (F.B a).inside (F.stageIndex ε hε i)
  have he : T.ambientRitz (F.ambient a) hD hd
      (H01_inclusion (F.P a).originalInside (F.commonInput ε hε hd3 hsmall).u) =
      H01_inclusion hD (T.ritz hd (F.stageInput ε hε i)) := by
    rw [← F.physicalInput ε hε hd3 hsmall i]
    letI := T.finite
    exact ambientTrialRitz_on_stage_input T.D (F.ambient a) hD T.V hd T.bounded
      (F.stageInput ε hε i)
  unfold output
  rw [he]
  exact inclusion_eLpNorm T.D (F.ambient a) hD (T.ritz hd (F.stageInput ε hε i)) ∞

theorem stage_growth (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (i : ℕ) :
    let C := (F.bank (catalogueDegreeIndex i)).constants
    F.stageOutput ε hε i ≠ ⊤ ∧
      (F.coefficient ε hε i * (C.signal*C.gamma^(catalogueDepthIndex i+1)))/C.reaction ≤
        (F.stageOutput ε hε i).toReal := by
  rw [← F.stageOutput_eq ε hε hd3 hsmall i]
  exact F.selected_growth ε hε hd3 hsmall i

end Public.SuppliedLocalized.BandBanks
end RitzPk.Completion
