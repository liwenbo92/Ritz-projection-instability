import RitzPk.Completion.Inputs.FrozenCommonInput
import RitzPk.Completion.Inputs.CatalogueTailGrowth
import RitzPk.Completion.Core.PersistentFixedFamily

/-!
# Fixed-input growth on the actual frozen persistent row

Every source and whole dual is read from the common catalogue. The
all-probe bound is freshly produced for this exact current full Pk space.
Other catalogue entries need neither resolution nor current-space
membership. Tail selection changes only the returned mesh history,
leaving the input, coefficients, banks and growth base fixed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory
open Geometry.PersistentReference Geometry.PersistentFixed Geometry.PersistentFrozen
open scoped Classical Topology ENNReal Distributions

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R} {hd : 2 ≤ d}

namespace DegreeBanks
variable (G : DegreeBanks I hd)

theorem commonInput_row_pairing (hd3 : 3 ≤ d) (ε₀ ε : ℝ) (hε₀ : 0 < ε₀)
    (hε₀one : ε₀ ≤ 1) (hε : 0 ≤ ε) (hsmall : ε₀/3 ≤ ε) (s t j : ℕ) :
    H01_dirichlet D (G.commonInput hd3 ε₀ ε hε₀ hε₀one hε hsmall).u
      ((G.bank s).dual
        (siblingLevel (retainedRow (G.shifts ε₀ hε₀) s t) j)
        (siblingLevel_positive _ _) (j+1)) =
      G.coefficients ε₀ hε₀ (catalogueEncode s t j) *
        H01_dirichlet D
          (H01_test D ((G.bank s).input
            (siblingLevel (retainedRow (G.shifts ε₀ hε₀) s t) j)
            (siblingLevel_positive _ _) (j+1)))
          ((G.bank s).dual
            (siblingLevel (retainedRow (G.shifts ε₀ hε₀) s t) j)
            (siblingLevel_positive _ _) (j+1)) := by
  have h := G.commonInput_pairing hd3 ε₀ ε hε₀ hε₀one hε hsmall (catalogueEncode s t j)
  simp only [G.sources_source, catalogueDepthIndex_encode, retainedLevel_encode] at h
  rw [catalogueDegreeIndex_encode] at h
  exact h

/-- The native frozen row stage. Its source index is `2J+N+1`, and its
absolute host level is the corresponding entry of the retained row. -/
def rowStage (ε₀ : ℝ) (hε₀ : 0 < ε₀) (s t N J : ℕ) : PhysicalStage d (s+1) :=
  .mapped D (raw hd (G.bank s) (G.birth s)
    (RowClock.sibling (retainedRow (G.shifts ε₀ hε₀) s t) N 2 (by norm_num)) J).mesh

/-- Pairing plus a freshly certified all-probe reaction on the actual
current row stage. No family-success premise occurs. -/
theorem row_current_growth (hd3 : 3 ≤ d) (ε₀ ε : ℝ) (hε₀ : 0 < ε₀)
    (hε₀one : ε₀ ≤ 1) (hε : 0 ≤ ε) (hsmall : ε₀/3 ≤ ε) (s t N J : ℕ) :
    physicalEssentialSup D ((G.rowStage ε₀ hε₀ s t N J).ambientOperator D
      (le_refl D) hd (G.commonInput hd3 ε₀ ε hε₀ hε₀one hε hsmall).u) ≠ ⊤ ∧
    (G.coefficients ε₀ hε₀ (catalogueEncode s t (2*J+N)) *
      ((G.bank s).frozen.signal*(G.bank s).frozen.gamma^(2*J+N+1))) /
        (G.bank s).frozen.reaction ≤
      (physicalEssentialSup D ((G.rowStage ε₀ hε₀ s t N J).ambientOperator D
        (le_refl D) hd (G.commonInput hd3 ε₀ ε hε₀ hε₀one hε hsmall).u)).toReal := by
  let C := RowClock.sibling (retainedRow (G.shifts ε₀ hε₀) s t) N 2 (by norm_num)
  let M := (raw hd (G.bank s) (G.birth s) C J).mesh
  let z := (G.bank s).dual (C.level J) (C.level_pos J) (C.depth J)
  have hspace : (G.rowStage ε₀ hε₀ s t N J).ambientSpace D (le_refl D) =
      (M.pkStage (s+1)).V :=
    RitzPk.Completion.PersistentFixed.ambientSpace_eq_of_mapped (le_refl D) M rfl
  have hz : z ∈ (G.rowStage ε₀ hε₀ s t N J).ambientSpace D (le_refl D) := by
    rw [hspace]
    exact frozen_dual_mem hd (G.bank s) (G.birth s) C J
  have hreact : ∀ v : (G.rowStage ε₀ hε₀ s t N J).ambientSpace D (le_refl D),
      |H01_dirichlet D v z| ≤
        (G.bank s).frozen.reaction*(physicalEssentialSup D v).toReal := by
    intro v
    let v' : (M.pkStage (s+1)).V := ⟨v.val, by rw [← hspace]; exact v.property⟩
    exact frozen_allProbe hd (G.bank s) (G.birth s) C J v'
  apply reaction_lower_bound D
    ((G.rowStage ε₀ hε₀ s t N J).ambientSpace D (le_refl D))
    ((G.rowStage ε₀ hε₀ s t N J).ambientOperator D (le_refl D) hd)
    ((G.rowStage ε₀ hε₀ s t N J).trial.ambientRitz_mem D (le_refl D) hd)
    ((G.rowStage ε₀ hε₀ s t N J).trial.ambientRitz_variational D (le_refl D) hd)
    ((G.rowStage ε₀ hε₀ s t N J).trial.ambientSupFinite D (le_refl D))
    ⟨z,hz⟩ (G.bank s).frozen.reaction_pos hreact
  have hpair := G.commonInput_row_pairing hd3 ε₀ ε hε₀ hε₀one hε hsmall s t (2*J+N)
  change _ ≤ |H01_dirichlet D (G.commonInput hd3 ε₀ ε hε₀ hε₀one hε hsmall).u z|
  change H01_dirichlet D (G.commonInput hd3 ε₀ ε hε₀ hε₀one hε hsmall).u z = _ at hpair
  rw [hpair, abs_mul, abs_of_nonneg
    (G.coefficients_range ε₀ hε₀ (catalogueEncode s t (2*J+N))).1]
  exact mul_le_mul_of_nonneg_left
    (frozen_signal hd (G.bank s) (G.birth s) C J)
    (G.coefficients_range ε₀ hε₀ (catalogueEncode s t (2*J+N))).1

/-- A tail offset, and every larger offset, gives the original degree's
growth base with its pregrading signal constant on the same common U. -/
theorem row_fixedInput_growth_tail (hd3 : 3 ≤ d) (ε₀ ε : ℝ) (hε₀ : 0 < ε₀)
    (hε₀one : ε₀ ≤ 1) (hε : 0 ≤ ε) (hsmall : ε₀/3 ≤ ε) (s t : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ J : ℕ,
      ((G.bank s).frozen.signal/(G.bank s).frozen.reaction) *
        (G.bank s).frozen.gamma^J ≤
      (physicalEssentialSup D ((G.rowStage ε₀ hε₀ s t N J).ambientOperator D
        (le_refl D) hd (G.commonInput hd3 ε₀ ε hε₀ hε₀one hε hsmall).u)).toReal := by
  obtain ⟨N₀,hN₀⟩ := retainedCoefficient_linear_tail_growth (G.shifts ε₀ hε₀)
    (G.bank s).frozen.gamma (G.bank s).frozen.gamma_gt_one s t
  refine ⟨N₀, ?_⟩
  intro N hN J
  have hsignal0 : 0 ≤ (G.bank s).frozen.signal/(G.bank s).frozen.reaction :=
    (div_pos (G.bank s).frozen.signal_pos (G.bank s).frozen.reaction_pos).le
  calc
    _ ≤ ((G.bank s).frozen.signal/(G.bank s).frozen.reaction) *
        (G.coefficients ε₀ hε₀ (catalogueEncode s t (2*J+N)) *
          (G.bank s).frozen.gamma^(2*J+N+1)) :=
      mul_le_mul_of_nonneg_left (hN₀ N hN J) hsignal0
    _ = (G.coefficients ε₀ hε₀ (catalogueEncode s t (2*J+N)) *
        ((G.bank s).frozen.signal*(G.bank s).frozen.gamma^(2*J+N+1))) /
          (G.bank s).frozen.reaction := by ring
    _ ≤ _ := (G.row_current_growth hd3 ε₀ ε hε₀ hε₀one hε hsmall s t N J).2

end DegreeBanks
end RitzPk.Completion.Inputs
