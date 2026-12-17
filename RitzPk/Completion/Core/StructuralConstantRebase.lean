import RitzPk.Completion.Core.PhysicalFamilies
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace StructuralConstants

/-- Directions of the five bounds needed to retain an existing family.
The new support must additionally lie inside every actual stage. -/
structure WeakensTo (C D : StructuralConstants d Ω) : Prop where
  support : C.support ⊆ D.support
  signal : D.signal ≤ C.signal
  growth : D.growth ≤ C.growth
  shape : C.shape ≤ D.shape
  sourceEnergy : C.sourceEnergy ≤ D.sourceEnergy

theorem WeakensTo.trans {C D E : StructuralConstants d Ω}
    (hCD : C.WeakensTo D) (hDE : D.WeakensTo E) : C.WeakensTo E where
  support := hCD.support.trans hDE.support
  signal := hDE.signal.trans hCD.signal
  growth := hDE.growth.trans hCD.growth
  shape := hCD.shape.trans hDE.shape
  sourceEnergy := hCD.sourceEnergy.trans hDE.sourceEnergy

/-- No realization or nonempty index is required for this empty-family
choice.  It is not itself a claim that a strong family exists. -/
def emptyChoice (d : ℕ) (Ω : TopologicalSpace.Opens (E d)) : StructuralConstants d Ω where
  support := ∅
  compact := isCompact_empty
  inside := empty_subset _
  signal := 1
  growth := 2
  shape := 1
  sourceEnergy := 0
  signal_pos := by norm_num
  growth_gt_one := by norm_num
  shape_pos := by norm_num
  sourceEnergy_nonneg := le_rfl

/-- One finite union and finite min/max step. -/
def combine (C D : StructuralConstants d Ω) : StructuralConstants d Ω where
  support := C.support ∪ D.support
  compact := C.compact.union D.compact
  inside := union_subset C.inside D.inside
  signal := min C.signal D.signal
  growth := min C.growth D.growth
  shape := max C.shape D.shape
  sourceEnergy := max C.sourceEnergy D.sourceEnergy
  signal_pos := lt_min C.signal_pos D.signal_pos
  growth_gt_one := lt_min C.growth_gt_one D.growth_gt_one
  shape_pos := C.shape_pos.trans_le (le_max_left _ _)
  sourceEnergy_nonneg := C.sourceEnergy_nonneg.trans (le_max_left _ _)

theorem weakensTo_combine_left (C D : StructuralConstants d Ω) :
    C.WeakensTo (combine C D) where
  support := subset_union_left
  signal := min_le_left _ _
  growth := min_le_left _ _
  shape := le_max_left _ _
  sourceEnergy := le_max_left _ _

theorem weakensTo_combine_right (C D : StructuralConstants d Ω) :
    D.WeakensTo (combine C D) where
  support := subset_union_right
  signal := min_le_right _ _
  growth := min_le_right _ _
  shape := le_max_right _ _
  sourceEnergy := le_max_right _ _

/-- Finite induction keeps the support equal to the actual union.
The empty step also covers an empty finite family without choosing a
fictitious member or assuming that its domain has a realization. -/
theorem exists_common_on_finset {I : Type*} (C : I → StructuralConstants d Ω)
    (s : Finset I) :
    ∃ D : StructuralConstants d Ω,
      D.support = ⋃ i ∈ s, (C i).support ∧ ∀ i ∈ s, (C i).WeakensTo D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨emptyChoice d Ω, ?_, ?_⟩
      · simp [emptyChoice]
      · intro i hi
        exact False.elim (by simpa using hi)
  | @insert i s hi ih =>
      obtain ⟨D, hsupport, hD⟩ := ih
      refine ⟨combine (C i) D, ?_, ?_⟩
      · change (C i).support ∪ D.support = ⋃ j ∈ insert i s, (C j).support
        rw [hsupport]
        simp
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact weakensTo_combine_left (C _) D
        · exact (hD j hj).trans (weakensTo_combine_right (C i) D)

theorem exists_common {I : Type*} [Fintype I]
    (C : I → StructuralConstants d Ω) :
    ∃ D : StructuralConstants d Ω,
      D.support = ⋃ i, (C i).support ∧ ∀ i, (C i).WeakensTo D := by
  obtain ⟨D, hsupport, hD⟩ := exists_common_on_finset C Finset.univ
  exact ⟨D, by simpa using hsupport, fun i => hD i (Finset.mem_univ i)⟩

end StructuralConstants

theorem PhysicalStage.shapeBound_mono {k : ℕ} (T : PhysicalStage d k)
    {κ κ' : ℝ} (hT : T.ShapeBound κ) (hκ : κ ≤ κ') : T.ShapeBound κ' := by
  cases T with
  | affine D hD M =>
      intro s
      exact ⟨(hT s).1, (hT s).2.trans hκ⟩
  | mapped D M =>
      intro i
      exact ⟨(hT i).1, (hT i).2.trans hκ⟩

namespace StrongFamily
variable {k : ℕ} {hd : 2 ≤ d} {sign : SourceSign}
  {C D : StructuralConstants d Ω} {ell Λ ν : ℝ}

/-- Retain every physical datum and weaken only its structural bounds.
The support-containment argument cannot be omitted on inner domains. -/
def rebase (F : StrongFamily Ω k hd sign C ell Λ ν) (hC : C.WeakensTo D)
    (hsupport : ∀ J, D.support ⊆ ((F.stage J).trial.D : Set (E d))) :
    StrongFamily Ω k hd sign D ell Λ ν where
  stage := F.stage
  inner := F.inner
  source := F.source
  sourceSupport := fun J => (F.sourceSupport J).trans hC.support
  supportInside := hsupport
  sourceSign := F.sourceSign
  sourceUnit := F.sourceUnit
  shape := fun J => (F.stage J).shapeBound_mono (F.shape J) hC.shape
  minimumPos := F.minimumPos
  grading := F.grading
  maximumTendsToZero := F.maximumTendsToZero
  logConstant := F.logConstant
  logConstant_pos := F.logConstant_pos
  linearLog := F.linearLog
  growth := by
    intro J hJ
    apply le_trans _ (F.growth J hJ)
    exact mul_le_mul hC.signal
      (pow_le_pow_left₀ (zero_lt_one.trans D.growth_gt_one).le hC.growth J)
      (pow_nonneg (zero_lt_one.trans D.growth_gt_one).le J) C.signal_pos.le
  energy := by
    intro hd3 J hJ
    exact (F.energy hd3 J hJ).trans
      (mul_le_mul_of_nonneg_right hC.sourceEnergy
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) J))
  allLogPowers := F.allLogPowers

/-- Exact stages contain the common support because it stays inside
the same original ambient domain. -/
def rebaseExact (F : StrongFamily Ω k hd sign C ell Λ ν)
    (hC : C.WeakensTo D) (hF : F.Exact) : StrongFamily Ω k hd sign D ell Λ ν :=
  F.rebase hC (fun J => by simpa only [hF J] using D.inside)

end StrongFamily
end RitzPk.Completion
