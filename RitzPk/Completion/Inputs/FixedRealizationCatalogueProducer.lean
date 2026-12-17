import RitzPk.Completion.Inputs.FrozenCommonInputGrowth
import RitzPk.Completion.Geometry.PersistentFrozenFamily

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set
open Geometry.PersistentReference Geometry.PersistentFixed Geometry.PersistentFrozen
open scoped Topology ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Keep the actual degree bank and its exact rate. This version permits
the same series and both rates to be used later for every geometry degree. -/
theorem DegreeBanks.fixed_family_at {hd : 2 ≤ d} {R : FixedRealization Ω}
    {I : Grid.InitialReservoir R} (G : DegreeBanks I hd) (hd3 : 3 ≤ d)
    (ell ε₀ ε : ℝ) (hell : 0 < ell) (hε₀ : 0 < ε₀) (hε₀one : ε₀ ≤ 1)
    (hε : 0 < ε) (hsmall : ε₀ / 3 ≤ ε) (s : ℕ) :
    ∃ C : StructuralConstants d Ω, C.support = I.support ∧
      C.signal = (G.bank s).frozen.signal / (G.bank s).frozen.reaction ∧
      C.growth = (G.bank s).frozen.gamma ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily Ω (s+1) hd .nonnegative C ell Λ ν,
          FixedInputGrowth F (G.commonInput hd3 ε₀ ε hε₀ hε₀one hε.le hsmall).u ∧
          Nonempty (Public.FixedFamilyExtras R (s+1) hd C ell Λ ν F) := by
  obtain ⟨P⟩ := familyData_exists hd (G.bank s) (G.birth s)
  refine ⟨P.constants, rfl, rfl, rfl, ?_⟩
  intro Λ ν hΛ hν
  obtain ⟨M,hM⟩ := rowSlopeThreshold_exists (G.bank s).frozen.rho ν
  obtain ⟨t,ht⟩ := retainedRow_unbounded (G.shifts ε₀ hε₀) s M
  let row := retainedRow (G.shifts ε₀ hε₀) s t
  have hslope : RowSlopeAdmissible (G.bank s).frozen.rho ν row := hM row ht
  have henergy : RowEnergyAdmissible (G.bank s).frozen.energy
      (G.bank s).frozen.normBase ε₀ row :=
    energyRowShift_admissible (fun i => (G.bank i).frozen.energy)
      (fun i => (G.bank i).frozen.normBase)
      (fun i => (zero_lt_one.trans (G.bank i).frozen.normBase_gt_one).le)
      ε₀ hε₀ s t
  obtain ⟨mStar,hmStar,hStar⟩ := exists_admissible_start P.b 0
  obtain ⟨Ngrade,hNgrade⟩ := tail_grading_threshold
    (a := P.a) (b := P.b) (Λ := Λ)
    (G.bank s).frozen.rho_pos (G.bank s).frozen.rho_lt_one hν
    mStar row hslope
  obtain ⟨Ngrowth,hNgrowth⟩ :=
    G.row_fixedInput_growth_tail hd3 ε₀ ε hε₀ hε₀one hε.le hsmall s t
  let N := max Ngrade Ngrowth
  obtain ⟨S⟩ := P.selected_exists row N mStar ell Λ ν ε₀ hell hΛ hν
    hε₀.le hε₀one henergy hStar (hNgrade N (le_max_left _ _))
  refine ⟨S.family, ?_, ⟨S.extras (by omega)⟩⟩
  intro J hJ
  have hstage : S.family.stage J = G.rowStage ε₀ hε₀ s t N J := S.stage_eq J
  change ((G.bank s).frozen.signal / (G.bank s).frozen.reaction) *
    (G.bank s).frozen.gamma ^ J ≤ _
  -- The domain inclusion depends on the stage. Transport both
  -- together before evaluating the common input.
  have hop (A B : PhysicalStage d (s+1)) (he : A = B)
      (hA : A.trial.D ≤ Ω) (hB : B.trial.D ≤ Ω) :
      A.ambientOperator Ω hA hd = B.ambientOperator Ω hB hd := by
    cases he
    rfl
  rw [hop _ _ hstage (S.family.inner J) (le_refl Ω)]
  exact hNgrowth N (le_max_right _ _) J

/-- An explicit producer with the exact I03 quantifier order. The
statement is expanded here to keep the lower module independent of the
public `FixedInputs` module and to avoid an import cycle. -/
theorem fixedRealizationCommonInput_at
    (hd3 : 3 ≤ d) (R : FixedRealization Ω) (I : Grid.InitialReservoir R)
    (ell ε : ℝ) (hell : 0 < ell) (hε : 0 < ε) :
    ∃ U : CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
      ∃ C : StructuralConstants d Ω, C.support = I.support ∧ tsupport U.value ⊆ C.support ∧
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily Ω k (by omega) .nonnegative C ell Λ ν,
          FixedInputGrowth F U.u ∧
            Nonempty (Public.FixedFamilyExtras R k (by omega) C ell Λ ν F) := by
  let hd : 2 ≤ d := by omega
  obtain ⟨G⟩ := degreeBanks_exists hd I
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀one : ε₀ ≤ 1 := min_le_right _ _
  have hsmall : ε₀ / 3 ≤ ε := by
    have hle : ε₀ ≤ ε := min_le_left _ _
    linarith
  let U := G.commonInput hd3 ε₀ ε hε₀ hε₀one hε.le hsmall
  refine ⟨U, ?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ s =>
    obtain ⟨C,hC,_,_,hfamily⟩ :=
      G.fixed_family_at hd3 ell ε₀ ε hell hε₀ hε₀one hε hsmall s
    refine ⟨C,hC,?_,hfamily⟩
    rw [hC]
    exact G.commonInput_support hd3 ε₀ ε hε₀ hε₀one hε.le hsmall

theorem fixedRealizationCommonInput_producer
    (hd3 : 3 ≤ d) (R : FixedRealization Ω)
    (ell ε : ℝ) (hell : 0 < ell) (hε : 0 < ε) :
    ∃ U : CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
      ∃ C : StructuralConstants d Ω, tsupport U.value ⊆ C.support ∧
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily Ω k (by omega) .nonnegative C ell Λ ν,
          FixedInputGrowth F U.u ∧
            Nonempty (Public.FixedFamilyExtras R k (by omega) C ell Λ ν F) := by
  obtain ⟨U,hU⟩ := fixedRealizationCommonInput_at hd3 R
    (Grid.initialReservoir (by omega : 0 < d) R) ell ε hell hε
  refine ⟨U,?_⟩
  intro k hk
  obtain ⟨C,_,hC,hfam⟩ := hU k hk
  exact ⟨C,hC,hfam⟩

end RitzPk.Completion.Inputs
