import RitzPk.Completion.Inputs.CatalogueRetainedRows
import RitzPk.Completion.Geometry.PersistentFrozenCatalogue
import RitzPk.Completion.Geometry.PersistentFrozenHistory
import RitzPk.Completion.Core.AllDegree

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory
open Geometry.PersistentReference Geometry.PersistentFixed Geometry.PersistentFrozen
open scoped Classical Topology ENNReal Distributions

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R}

/-- Primitive frozen data, produced from the inherited enclosed-seed
constructor. There is no common input or successful mesh family field. -/
structure DegreeBanks (I : Grid.InitialReservoir R) (hd : 2 ≤ d) where
  seed : ∀ s : ℕ, EnclosedSeed d (s+1)
  bank : ∀ s : ℕ, PacketBank I (seed s)
  birth : ∀ s : ℕ, BirthBudget I ((bank s).toSiblingBank hd)

theorem degreeBanks_exists (hd : 2 ≤ d) (I : Grid.InitialReservoir R) :
    Nonempty (DegreeBanks I hd) := by
  let seeds : ∀ s : ℕ, EnclosedSeed d (s+1) :=
    fun s => Classical.choice (enclosedSeedExists d (s+1) hd (by omega))
  let banks : ∀ s : ℕ, PacketBank I (seeds s) :=
    fun s => Classical.choice (packetBank_of_seed I (seeds s) hd (by omega))
  let births : ∀ s : ℕ, BirthBudget I ((banks s).toSiblingBank hd) :=
    fun s => Classical.choice
      (birthBudget_exists (by omega : 0<d) I ((banks s).toSiblingBank hd))
  exact ⟨⟨seeds,banks,births⟩⟩

namespace DegreeBanks
variable {hd : 2 ≤ d} (G : DegreeBanks I hd)

def shifts (ε₀ : ℝ) (hε₀ : 0 < ε₀) : ℕ → ℕ :=
  energyRowShift (fun s => (G.bank s).frozen.energy)
    (fun s => (G.bank s).frozen.normBase)
    (fun s => (zero_lt_one.trans (G.bank s).frozen.normBase_gt_one).le) ε₀ hε₀

def sources (ε₀ : ℝ) (hε₀ : 0 < ε₀) : OpenHostSources D :=
  openHostSources hd (fun i => catalogueDegreeIndex i+1)
    (fun i => G.seed (catalogueDegreeIndex i))
    (fun i => G.bank (catalogueDegreeIndex i))
    (retainedLevel (G.shifts ε₀ hε₀)) (fun i => catalogueDepthIndex i+1)
    (retainedLevel_positive _) (retainedLevel_injective _)

@[simp] theorem sources_source (ε₀ : ℝ) (hε₀ : 0 < ε₀) (i : ℕ) :
    (G.sources ε₀ hε₀).source i =
      (G.bank (catalogueDegreeIndex i)).input
        (retainedLevel (G.shifts ε₀ hε₀) i) (retainedLevel_positive _ i)
        (catalogueDepthIndex i+1) := rfl

def coefficients (ε₀ : ℝ) (hε₀ : 0 < ε₀) : ℕ → ℝ :=
  levelCoefficient (retainedLevel (G.shifts ε₀ hε₀))

theorem coefficients_range (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∀ i, 0 ≤ G.coefficients ε₀ hε₀ i ∧ G.coefficients ε₀ hε₀ i ≤ 1 :=
  levelCoefficient_range _ (retainedLevel_positive _)

theorem source_norm_budget (hd3 : 3 ≤ d) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hε₀one : ε₀ ≤ 1) (i : ℕ) :
    ‖H01_gradient D (H01_test D ((G.sources ε₀ hε₀).source i))‖ ≤
      catalogueNormBudget ε₀ (retainedAddress (G.shifts ε₀ hε₀) i) := by
  rw [G.sources_source ε₀ hε₀ i]
  apply row_norm_budget_of_squared_scaling d
    (retainedAddress (G.shifts ε₀ hε₀) i).1 (catalogueDepthIndex i) hd3
    _ (G.bank (catalogueDegreeIndex i)).frozen.energy
    (G.bank (catalogueDegreeIndex i)).frozen.normBase ε₀ (norm_nonneg _)
    (G.bank (catalogueDegreeIndex i)).frozen.energy_pos.le
    (zero_lt_one.trans (G.bank (catalogueDegreeIndex i)).frozen.normBase_gt_one).le
    hε₀.le hε₀one
  · exact energyRowShift_admissible (fun s => (G.bank s).frozen.energy)
      (fun s => (G.bank s).frozen.normBase)
      (fun s => (zero_lt_one.trans (G.bank s).frozen.normBase_gt_one).le) ε₀ hε₀
      (catalogueDegreeIndex i) (catalogueRowCopy i)
  · exact (G.bank (catalogueDegreeIndex i)).input_energySquared hd
      (retainedLevel (G.shifts ε₀ hε₀) i) (retainedLevel_positive _ i)
      (catalogueDepthIndex i+1)

theorem summable_sources (hd3 : 3 ≤ d) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hε₀one : ε₀ ≤ 1) :
    Summable (fun i => G.coefficients ε₀ hε₀ i •
      H01_test D ((G.sources ε₀ hε₀).source i)) := by
  apply (G.sources ε₀ hε₀).summable hd _
    (fun i => catalogueNormBudget ε₀ (retainedAddress (G.shifts ε₀ hε₀) i))
  · intro i
    rw [abs_of_nonneg (G.coefficients_range ε₀ hε₀ i).1]
    exact (G.coefficients_range ε₀ hε₀ i).2
  · exact enumeratedCatalogueBudget_summable ε₀ _ (retainedAddress_injective _)
  · exact G.source_norm_budget hd3 ε₀ hε₀ hε₀one

/-- The actual input, already containing every degree and all retained
rows, is formed before a mesh grading pair is supplied. -/
def commonInput (hd3 : 3 ≤ d) (ε₀ ε : ℝ) (hε₀ : 0 < ε₀)
    (hε₀one : ε₀ ≤ 1) (hε : 0 ≤ ε) (hsmall : ε₀/3 ≤ ε) : CommonInput D ε :=
  commonInputOfBudgetedCatalogue (G.sources ε₀ hε₀) hd
    (retainedAddress (G.shifts ε₀ hε₀)) (retainedAddress_injective _)
    ε₀ ε hε₀.le hε hsmall (G.source_norm_budget hd3 ε₀ hε₀ hε₀one)

@[simp] theorem commonInput_u (hd3 : 3 ≤ d) (ε₀ ε : ℝ) (hε₀ : 0 < ε₀)
    (hε₀one : ε₀ ≤ 1) (hε : 0 ≤ ε) (hsmall : ε₀/3 ≤ ε) :
    (G.commonInput hd3 ε₀ ε hε₀ hε₀one hε hsmall).u =
      (G.sources ε₀ hε₀).input (G.coefficients ε₀ hε₀) := rfl

theorem commonInput_support (hd3 : 3 ≤ d) (ε₀ ε : ℝ) (hε₀ : 0 < ε₀)
    (hε₀one : ε₀ ≤ 1) (hε : 0 ≤ ε) (hsmall : ε₀/3 ≤ ε) :
    tsupport (G.commonInput hd3 ε₀ ε hε₀ hε₀one hε hsmall).value ⊆ I.support :=
  (G.sources ε₀ hε₀).value_support (G.coefficients ε₀ hε₀)

/-- Exact pairing against any selected entry's entire frozen local dual.
The later row mesh may refine other entries in any way; no inactive
source is required to belong to that finite-element space. -/
theorem commonInput_pairing (hd3 : 3 ≤ d) (ε₀ ε : ℝ) (hε₀ : 0 < ε₀)
    (hε₀one : ε₀ ≤ 1) (hε : 0 ≤ ε) (hsmall : ε₀/3 ≤ ε) (i : ℕ) :
    H01_dirichlet D (G.commonInput hd3 ε₀ ε hε₀ hε₀one hε hsmall).u
      ((G.bank (catalogueDegreeIndex i)).dual
        (retainedLevel (G.shifts ε₀ hε₀) i) (retainedLevel_positive _ i)
        (catalogueDepthIndex i+1)) =
      G.coefficients ε₀ hε₀ i *
        H01_dirichlet D (H01_test D ((G.sources ε₀ hε₀).source i))
          ((G.bank (catalogueDegreeIndex i)).dual
            (retainedLevel (G.shifts ε₀ hε₀) i) (retainedLevel_positive _ i)
            (catalogueDepthIndex i+1)) := by
  rw [G.commonInput_u]
  exact (G.sources ε₀ hε₀).input_pairing_local _
    (G.summable_sources hd3 ε₀ hε₀ hε₀one) i
    ((G.bank (catalogueDegreeIndex i)).localDual
      (retainedLevel (G.shifts ε₀ hε₀) i) (retainedLevel_positive _ i)
      (catalogueDepthIndex i+1))

end DegreeBanks

/-- This lower existence statement is a construction from the inherited
seed producer and an actual fixed realization. It carries no later
instability claim and therefore does not replace I03's public theorem. -/
theorem frozenCommonInput_exists (hd3 : 3 ≤ d) (R : FixedRealization D)
    (ε : ℝ) (hε : 0 < ε) : Nonempty (CommonInput D ε) := by
  let hd : 2 ≤ d := by omega
  let I := Grid.initialReservoir (by omega : 0<d) R
  obtain ⟨G⟩ := degreeBanks_exists hd I
  let ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have hsmall : ε₀/3 ≤ ε := by
    have hle : ε₀ ≤ ε := min_le_left _ _
    linarith
  exact ⟨G.commonInput hd3 ε₀ ε hε₀ (min_le_right _ _) hε.le hsmall⟩

end RitzPk.Completion.Inputs
