import RitzMain.Analysis.FullAffineP1Space

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped BigOperators ENNReal

variable {d : ℕ} {ι : Type*}

/-- Every member of the actual H01 space satisfying all local restrictions. -/
def fullLocalRange (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (P : ∀ i, Submodule ℝ (CellFunctionL2 (cells i))) : Submodule ℝ (H01 Ω) :=
  ⨅ i, (P i).comap (cellRestriction Ω (cells i)).toLinearMap

theorem mem_fullLocalRange_iff (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (P : ∀ i, Submodule ℝ (CellFunctionL2 (cells i))) (u : H01 Ω) :
    u ∈ fullLocalRange Ω cells P ↔ ∀ i, cellRestriction Ω (cells i) u ∈ P i := by
  simp only [fullLocalRange, Submodule.mem_iInf, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe]

theorem fullLocalRange_mono (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    {P Q : ∀ i, Submodule ℝ (CellFunctionL2 (cells i))} (h : ∀ i, P i ≤ Q i) :
    fullLocalRange Ω cells P ≤ fullLocalRange Ω cells Q := by
  intro u hu
  exact (mem_fullLocalRange_iff Ω cells Q u).mpr fun i =>
    h i ((mem_fullLocalRange_iff Ω cells P u).mp hu i)

def fullLocalRestriction (Ω : TopologicalSpace.Opens (E d)) (cells : ι → Set (E d))
    (P : ∀ i, Submodule ℝ (CellFunctionL2 (cells i))) :
    fullLocalRange Ω cells P →ₗ[ℝ] ∀ i, P i where
  toFun u i := ⟨cellRestriction Ω (cells i) (u : H01 Ω),
    (mem_fullLocalRange_iff Ω cells P (u : H01 Ω)).mp u.property i⟩
  map_add' u v := by
    funext i
    apply Subtype.ext
    exact map_add (cellRestriction Ω (cells i)) (u : H01 Ω) (v : H01 Ω)
  map_smul' c u := by
    funext i
    apply Subtype.ext
    exact map_smul (cellRestriction Ω (cells i)) c (u : H01 Ω)

variable [Fintype ι]

theorem fullLocalRestriction_injective (Ω : TopologicalSpace.Opens (E d))
    (cells : ι → Set (E d)) (P : ∀ i, Submodule ℝ (CellFunctionL2 (cells i)))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hcover : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i) :
    Function.Injective (fullLocalRestriction Ω cells P) := by
  intro u v huv
  apply Subtype.ext
  apply H01_value_injective Ω
  apply Lp.ext
  have hrestrict (i : ι) : cellRestriction Ω (cells i) (u : H01 Ω) =
      cellRestriction Ω (cells i) (v : H01 Ω) :=
    congrArg Subtype.val (congrFun huv i)
  have hae (i : ι) : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ cells i →
      H01_value Ω (u : H01 Ω) x = H01_value Ω (v : H01 Ω) x := by
    apply (ae_restrict_iff' (hcell i)).mp
    have heq : (cellRestriction Ω (cells i) (u : H01 Ω) : E d → ℝ) =ᵐ[volume.restrict (cells i)]
        (cellRestriction Ω (cells i) (v : H01 Ω) : E d → ℝ) := by rw [hrestrict i]
    exact (cellRestriction_ae Ω (cells i) (u : H01 Ω)).symm.trans
      (heq.trans (cellRestriction_ae Ω (cells i) (v : H01 Ω)))
  have hall : ∀ᵐ x ∂(volume : Measure (E d)), ∀ i, x ∈ cells i →
      H01_value Ω (u : H01 Ω) x = H01_value Ω (v : H01 Ω) x := ae_all_iff.mpr hae
  have hzero_u := (H01_zero_outside Ω (u : H01 Ω).property).1
  have hzero_v := (H01_zero_outside Ω (v : H01 Ω).property).1
  filter_upwards [hcover, hall, hzero_u, hzero_v] with x hc ha hu0 hv0
  by_cases hx : x ∈ (Ω : Set (E d))
  · obtain ⟨i, hi⟩ := hc hx
    exact ha i hi
  · exact (hu0 hx).trans (hv0 hx).symm

theorem fullLocalRange_finiteDimensional (Ω : TopologicalSpace.Opens (E d))
    (cells : ι → Set (E d)) (P : ∀ i, Submodule ℝ (CellFunctionL2 (cells i)))
    (hP : ∀ i, FiniteDimensional ℝ (P i)) (hcell : ∀ i, MeasurableSet (cells i))
    (hcover : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i) :
    FiniteDimensional ℝ (fullLocalRange Ω cells P) := by
  letI (i : ι) : FiniteDimensional ℝ (P i) := hP i
  exact FiniteDimensional.of_injective (fullLocalRestriction Ω cells P)
    (fullLocalRestriction_injective Ω cells P hcell hcover)

theorem fullLocalRange_finiteDimensional_of_cover (Ω : TopologicalSpace.Opens (E d))
    (cells : ι → Set (E d)) (P : ∀ i, Submodule ℝ (CellFunctionL2 (cells i)))
    (hP : ∀ i, FiniteDimensional ℝ (P i)) (hcell : ∀ i, MeasurableSet (cells i))
    (hcover : (Ω : Set (E d)) ⊆ ⋃ i, cells i) :
    FiniteDimensional ℝ (fullLocalRange Ω cells P) :=
  fullLocalRange_finiteDimensional Ω cells P hP hcell
    (Filter.Eventually.of_forall (fun _ hx => mem_iUnion.mp (hcover hx)))

/-- A separate generic bound theorem, useful also for bounded mapped
polynomials and variable-degree cells. No evaluation of an Lp class on a face. -/
theorem essentialSup_ne_top_of_finite_local_bounds (Ω : TopologicalSpace.Opens (E d))
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hcover : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (u : H01 Ω) (C : ι → ℝ)
    (hbound : ∀ i, ∀ᵐ x ∂volume.restrict (cells i), ‖H01_value Ω u x‖ ≤ C i) :
    eLpNorm (H01_value Ω u) ⊤ (volume.restrict (Ω : Set (E d))) ≠ ⊤ := by
  classical
  let M := ∑ i, max 0 (C i)
  have hle (i : ι) : C i ≤ M :=
    (le_max_right 0 (C i)).trans (Finset.single_le_sum (fun j _ => le_max_left 0 (C j))
      (Finset.mem_univ i))
  have hall : ∀ᵐ x ∂(volume : Measure (E d)), ∀ i, x ∈ cells i →
      ‖H01_value Ω u x‖ ≤ C i :=
    ae_all_iff.mpr fun i => (ae_restrict_iff' (hcell i)).mp (hbound i)
  have h : ∀ᵐ x ∂volume.restrict (Ω : Set (E d)), ‖H01_value Ω u x‖ ≤ M := by
    apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    filter_upwards [hall, hcover] with x hx hc hxΩ
    obtain ⟨i, hi⟩ := hc hxΩ
    exact (hx i hi).trans (hle i)
  rw [eLpNorm_exponent_top]
  exact ((eLpNormEssSup_le_of_ae_bound h).trans_lt ENNReal.ofReal_lt_top).ne

end RitzPk
