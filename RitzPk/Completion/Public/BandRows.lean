import RitzPk.Completion.Public.BandNormalized
import RitzPk.Completion.Inputs.CatalogueTailGrowth
import RitzPk.Completion.Public.SuppliedLocalizedEstimates

/-! A selected catalogue entry, normalized only after placing the physical
profile. The row and tail may be chosen after the series is fixed. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.SuppliedLocalized.BandBanks
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs Set
open scoped Topology Distributions ENNReal Classical
variable {d : ℕ} {O : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  (F : BandBanks O hd) (ε : ℝ) (hε : 0 < ε)

/-- A single global tolerance. Small energy requests are retained exactly. -/
def requestedInput (hd3 : 3 ≤ d) : CommonInput O ε := by
  let δ := min 1 ε
  have hδ : 0 < δ := lt_min zero_lt_one hε
  let U := F.commonInput δ hδ hd3 (min_le_left _ _)
  exact ⟨U.u,U.value,U.representation,U.nonnegative,U.continuous,U.unit,U.compact,
    U.inside,U.accumulation,U.accumulationInside,U.smoothOff,U.energy.trans (min_le_right _ _)⟩

theorem requestedInput_properties (hd3 : 3 ≤ d) :
    let U := F.requestedInput ε hε hd3
    U.accumulation = F.G.center ∧ tsupport U.value ⊆ F.G.common ∧
    (∀ x, U.value x ≤ 1) ∧ ‖H01_gradient O U.u‖ < ε ∧
      ‖H01_gradient O U.u‖^2 ≤ (min 1 ε)^2/9 := by
  let δ := min 1 ε
  have hδ : 0 < δ := lt_min zero_lt_one hε
  have hs : δ ≤ 1 := min_le_left _ _
  have he := F.energy δ hδ hd3 hs
  exact ⟨rfl,F.support δ hδ hd3 hs,
    fun x => ((F.sources δ hδ).value_range (F.coefficient δ hδ)
      (levelCoefficient_range _ (retainedLevel_positive (F.cut δ hδ))) x).2,
    he.1.trans_le (min_le_right _ _),he.2⟩

def atPair (s : ℕ) (ell : ℝ) :=
  structuralConstants (F.B (Nat.unpair s).2) (F.P (Nat.unpair s).2)
    (F.H (Nat.unpair s).2).toHostSelection hd (F.bank s) ell

theorem atPair_support (s : ℕ) (ell : ℝ) :
    (F.atPair s ell).support = F.G.common :=
  (F.H (Nat.unpair s).2).common_eq

abbrev Entry (s : ℕ) (L factor : ℝ) (m n : ℕ) :=
  NormalizedInsertion (F.B (Nat.unpair s).2) (F.P (Nat.unpair s).2)
    (F.H (Nat.unpair s).2).toHostSelection ((Nat.unpair s).1+1) hd
    (F.bank s).constants L factor m n

def currentOutput {s : ℕ} {L factor : ℝ} {m n : ℕ} (Y : F.Entry s L factor m n)
    (u : H01 O) : ℝ≥0∞ :=
  physicalEssentialSup (F.ambient (Nat.unpair s).2)
    ((Y.replacement.mesh.pkStage ((Nat.unpair s).1+1)).ambientRitz
      (F.ambient (Nat.unpair s).2) ((F.B (Nat.unpair s).2).inside m) hd
      (H01_inclusion (F.P (Nat.unpair s).2).originalInside u))

/-- Freeze chart constants for a pair before choosing a row. The equality
witnesses for the source and dual are used before passing to real norms. -/
theorem normalization_for_pair (hd3 : 3 ≤ d) (hs : ε ≤ 1) (s : ℕ) :
    ∃ L factor : ℝ, 0 < L ∧ 1 ≤ factor ∧ ∀ i m n : ℕ,
      catalogueDegreeIndex i = s → F.stageIndex ε hε i = m →
      catalogueDepthIndex i + 1 = n →
      ∃ Y : F.Entry s L factor m n,
        (F.coefficient ε hε i * ((F.bank s).constants.signal *
          (F.bank s).constants.gamma^n))/(F.bank s).constants.reaction ≤
            (F.currentOutput Y (F.commonInput ε hε hd3 hs).u).toReal := by
  obtain ⟨L,f,hL,hf,hY⟩ := normalized_insertions_preserve_certificate hd
    (F.B (Nat.unpair s).2) (F.P (Nat.unpair s).2)
    (F.H (Nat.unpair s).2).toHostSelection (F.bank s)
  refine ⟨L,f,hL,hf,?_⟩
  intro i m n hi hm hn
  subst s
  subst m
  subst n
  obtain ⟨Y,hinput,hdual⟩ := hY _ (F.ready ε hε i) (catalogueDepthIndex i+1)
  let W := (F.witness ε hε i).repack Y.certificate hinput hdual
  refine ⟨Y,?_⟩
  exact (Geometry.SuppliedNormalized.PlacedLocality.selected_growth_of_budget
    (G := F.sources ε hε) (j := i) (L := W) (hprofile := rfl)
    (hO := (F.P (bandLabel i)).originalInside)
    (hD := (F.B (bandLabel i)).inside (F.stageIndex ε hε i))
    hd (F.bank (catalogueDegreeIndex i)).constants.reaction_pos
    (F.coefficient ε hε)
    (fun l => catalogueNormBudget ε (retainedAddress (F.cut ε hε) l))
    (levelCoefficient_range _ (retainedLevel_positive (F.cut ε hε)))
    (enumeratedCatalogueBudget_summable ε _ (retainedAddress_injective (F.cut ε hε)))
    (F.source_budget ε hε hd3 hs)).2

def physicalRow (s t : ℕ) : ℕ :=
  retainedRow (F.cut (min 1 ε) (lt_min zero_lt_one hε)) s t

def indexOnRow (s t j : ℕ) : ℕ :=
  (F.H (Nat.unpair s).2).shift + siblingLevel (F.physicalRow ε hε s t) j

theorem normalized_rows (hd3 : 3 ≤ d) (s : ℕ) (ell : ℝ) :
    ∃ L factor : ℝ, 0 < L ∧ 1 ≤ factor ∧ ∃ start : ℕ → ℕ,
      ∀ t N : ℕ, start t ≤ N → ∀ J : ℕ,
        ∃ Y : F.Entry s L factor (F.indexOnRow ε hε s t (2*J+N)) (2*J+N+1),
          (F.atPair s ell).signal * (F.atPair s ell).growth^J ≤
            (F.currentOutput Y (F.requestedInput ε hε hd3).u).toReal := by
  let δ := min 1 ε
  have hδ : 0 < δ := lt_min zero_lt_one hε
  have hs : δ ≤ 1 := min_le_left _ _
  let C := (F.bank s).constants
  obtain ⟨L,f,hL,hf,hY⟩ := F.normalization_for_pair δ hδ hd3 hs s
  have tails := retainedCoefficient_linear_tail_growth (F.cut δ hδ)
    C.gamma C.gamma_gt_one s
  let start := fun t => Classical.choose (tails t)
  refine ⟨L,f,hL,hf,start,?_⟩
  intro t N hN J
  let i := catalogueEncode s t (2*J+N)
  have hi : catalogueDegreeIndex i = s := catalogueDegreeIndex_encode _ _ _
  have hm : F.stageIndex δ hδ i = F.indexOnRow ε hε s t (2*J+N) := by
    unfold stageIndex bandLabel indexOnRow physicalRow
    rw [hi]
    exact congrArg (fun x => (F.H (Nat.unpair s).2).shift + x)
      (retainedLevel_encode (F.cut δ hδ) s t (2*J+N))
  obtain ⟨Y,hY'⟩ := hY i _ _ hi hm
    (congrArg (fun x : ℕ => x+1) (catalogueDepthIndex_encode s t (2*J+N)))
  refine ⟨Y,?_⟩
  have h := Classical.choose_spec (tails t) N hN J
  have hc := (div_pos C.signal_pos C.reaction_pos).le
  calc
    _ ≤ (C.signal/C.reaction) * (F.coefficient δ hδ i * C.gamma^(2*J+N+1)) :=
      mul_le_mul_of_nonneg_left h hc
    _ = (F.coefficient δ hδ i * (C.signal*C.gamma^(2*J+N+1)))/C.reaction := by ring
    _ ≤ _ := hY'

end RitzPk.Completion.Public.SuppliedLocalized.BandBanks
