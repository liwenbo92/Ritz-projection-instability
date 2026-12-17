import RitzPk.FitV8COneNormal
import RitzPk.RawSupplyApplications
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.SuppliedLocalized.BandBanks
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs Set
open scoped Topology Distributions ENNReal Classical
variable {d : ℕ} {O : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  (F : BandBanks O hd) (ε : ℝ) (hε : 0 < ε)

def OnCell {s : ℕ} {L factor : ℝ} {m n : ℕ} (Y : F.Entry s L factor m n) : Prop :=
  tsupport (Y.certificate.input : E d → ℝ) ⊆
    interior (((F.B (Nat.unpair s).2).mesh m).T Y.replacement.host).cell

theorem cell_normalization (hd3 : 3 ≤ d) (hs : ε ≤ 1) (s : ℕ) :
    ∃ L factor : ℝ, 0 < L ∧ 1 ≤ factor ∧ ∀ i m n : ℕ,
      catalogueDegreeIndex i = s → F.stageIndex ε hε i = m →
      catalogueDepthIndex i + 1 = n →
      ∃ Y : F.Entry s L factor m n, F.OnCell Y ∧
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
  refine ⟨Y,?_,?_⟩
  · unfold OnCell
    rw [Y.host_eq]
    exact W.input_support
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

theorem cell_rows (hd3 : 3 ≤ d) (s : ℕ) (ell : ℝ) :
    ∃ L factor : ℝ, 0 < L ∧ 1 ≤ factor ∧ ∃ start : ℕ → ℕ,
      ∀ t N : ℕ, start t ≤ N → ∀ J : ℕ,
        ∃ Y : F.Entry s L factor (F.indexOnRow ε hε s t (2*J+N)) (2*J+N+1), F.OnCell Y ∧
          (F.atPair s ell).signal * (F.atPair s ell).growth^J ≤
            (F.currentOutput Y (F.requestedInput ε hε hd3).u).toReal := by
  let δ := min 1 ε
  have hδ : 0 < δ := lt_min zero_lt_one hε
  have hs : δ ≤ 1 := min_le_left _ _
  let C := (F.bank s).constants
  obtain ⟨L,f,hL,hf,hY⟩ := F.cell_normalization δ hδ hd3 hs s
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
  obtain ⟨Y,hcell,hY'⟩ := hY i _ _ hi hm
    (congrArg (fun x : ℕ => x+1) (catalogueDepthIndex_encode s t (2*J+N)))
  refine ⟨Y,hcell,?_⟩
  have h := Classical.choose_spec (tails t) N hN J
  have hc := (div_pos C.signal_pos C.reaction_pos).le
  calc
    _ ≤ (C.signal/C.reaction) * (F.coefficient δ hδ i * C.gamma^(2*J+N+1)) :=
      mul_le_mul_of_nonneg_left h hc
    _ = (F.coefficient δ hδ i * (C.signal*C.gamma^(2*J+N+1)))/C.reaction := by ring
    _ ≤ _ := hY'

end RitzPk.Completion.Public.SuppliedLocalized.BandBanks
