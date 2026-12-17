import RitzPk.Completion.Public.PersistentSeedRun
import RitzPk.Completion.Public.PolynomialImageBounds

/-! Uniform metric estimates on the very same seeded grid.
A positive birth stamp implies containment in the initial reservoir,
including after any number of exterior refinements. This keeps every
frontier contact on a zero-stamp cell. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.SeedGrid
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open PersistentFrozen GridLedger
variable {D : Bank I K}

theorem uniform_shapes (U : Budget D) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {j q : ℕ} (X : State U j q), NodalImage.RefShape X.grid.subdivision.mesh κ := by
  obtain ⟨_,_,κ,_,_,hκ,hshape⟩ := exists_birth_descendant_bounds
    (by omega : 0 < n+1) U.κ U.κ_pos
  refine ⟨κ,hκ,?_⟩
  intro j q X t
  let Y := X.lineage t
  have h := (hshape Y.birth (X.invariant t).inradius (X.invariant t).shape Y.descendant).2.2
  rw [Y.basis_eq,orderedReferenceBasis_hull] at h
  exact h

namespace Budget
variable (U : Budget D)

def upper : ℝ := U.c * U.b / U.rates.descendant

theorem upper_pos : 0 < U.upper := div_pos (mul_pos U.c_pos U.b_pos) U.rates.descendant_pos

theorem max_upper {j q : ℕ} (Y : State U j q) :
    Y.grid.subdivision.mesh.maxDiameter ≤ U.upper * dyadic q := by
  apply csSup_le Y.grid.subdivision.mesh.diameterValues_nonempty
  rintro _ ⟨t,rfl⟩
  have hb : (stamp (Y.lineage t)).2 ≤ U.b := by
    apply (div_le_iff₀ (dyadic_pos _)).mpr
    exact (Y.invariant t).maximum
  apply le_of_mul_le_mul_left _ U.rates.descendant_pos
  calc
    _ ≤ dyadic q * (U.c * (stamp (Y.lineage t)).2) :=
      (U.compare Y.grid Y.lineage Y.invariant t).1
    _ ≤ dyadic q * (U.c * U.b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb U.c_pos.le) (dyadic_pos _).le
    _ = _ := by
      unfold upper
      field_simp [U.rates.descendant_pos.ne'] <;> ring

variable (hi : I.support ⊆ (B : Set (E (n+1)))) (P : Parameters)
  (r : ℕ → ℕ) (hm : StrictMono r) (hs : 1 ≤ r 0)

theorem positive_inside (j : ℕ) (t : Fin (U.raw hi P r hm hs j).mesh.n)
    (ht : 0 < ((U.stream hi P r hm hs j).lineage t).birthStage) :
    ((U.raw hi P r hm hs j).mesh.T t).cell ⊆ I.support := by
  induction j with
  | zero => exact (ht.not_ge ((U.stream hi P r hm hs 0).invariant t).stage).elim
  | succ j ih =>
    let Y := U.stream hi P r hm hs (j+1)
    by_cases he : (Y.lineage t).birthStage = j+1
    · have hhost : (anchorCell I (r (j+1)) Y.positive).cell ⊆ I.support :=
        (ReservoirState.start I).host_inside_support (r (j+1)) Y.positive
      exact (Y.allocation (Nat.succ_pos _) t he).trans hhost
    · let E' := U.edge hi P r hm hs j
      have hp : ((U.stream hi P r hm hs j).lineage (E'.step.parent t)).birthStage =
          (Y.lineage t).birthStage := congrArg Prod.fst (E'.keep t he)
      have hpos : 0 < ((U.stream hi P r hm hs j).lineage (E'.step.parent t)).birthStage := by
        rw [hp]
        exact ht
      exact (E'.step.subset t).trans (ih (E'.step.parent t) hpos)

theorem frontier_floor (j : ℕ) (t : Fin (U.raw hi P r hm hs j).mesh.n)
    (ht : (((U.raw hi P r hm hs j).mesh.T t).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty) :
    U.rates.creation * dyadic (r j) ≤ diam ((U.raw hi P r hm hs j).mesh.T t).cell := by
  apply (U.stream hi P r hm hs j).toState.zero_lower t
  by_contra h
  obtain ⟨x,hx,hx'⟩ := ht
  have hin := I.support_inside (U.positive_inside hi P r hm hs j t (Nat.pos_of_ne_zero h) hx)
  exact hx'.2 (by simpa only [Ω.isOpen.interior_eq] using hin)

theorem max_lower (j : ℕ) :
    U.rates.creation * dyadic (r j) ≤ (U.raw hi P r hm hs j).mesh.maxDiameter := by
  let M := (U.raw hi P r hm hs j).mesh
  let i : Fin M.n := ⟨0,M.nPos⟩
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty (by omega : 0 < n+1) Ω M.bounded
    ((M.interiorsNonempty i).mono (M.interiorsFit i))
  have hz' := frontier_subset_closure hz
  rw [M.cover] at hz'
  obtain ⟨t,ht⟩ := mem_iUnion.mp hz'
  exact (U.frontier_floor hi P r hm hs j t ⟨z,ht,hz⟩).trans
    (CompatibleNodal.cell_diameter_le_maximum M t)

end Budget

/-- The three metric constants, support, placement coefficient and
creation and descendant lower bounds precede all clocks, even when
the admissible dyadic gaps are unbounded. -/
theorem equal_clock_estimates (I : Grid.InitialReservoir R)
    (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (hi : I.support ⊆ (B : Set (E (n+1)))) (K : S.CanonicalInputs hk) :
    ∃ (G : Bounds K) (κ lo up : ℝ), 0 < κ ∧ 0 < lo ∧ 0 < up ∧
      ∀ (P : Parameters) (r : ℕ → ℕ), StrictMono r → 1 ≤ r 0 →
        ∃ X : ReferenceRun R (G.calibration I hi P) r r, ∀ j,
          NodalImage.RefShape (X.raw j).mesh κ ∧
          (lo * dyadic (r j) ≤ (X.raw j).mesh.maxDiameter ∧
            (X.raw j).mesh.maxDiameter ≤ up * dyadic (r j)) ∧
          ∀ t, (((X.raw j).mesh.T t).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
            lo * dyadic (r j) ≤ diam ((X.raw j).mesh.T t).cell := by
  obtain ⟨D⟩ := bank_exists I ha K
  obtain ⟨U⟩ := budget_exists D
  obtain ⟨κ,hκ,hshape⟩ := uniform_shapes U
  refine ⟨U.rates.bounds,κ,U.rates.creation,U.upper,hκ,U.rates.creation_pos,U.upper_pos,?_⟩
  intro P r hm hs
  refine ⟨U.run hi P r hm hs,?_⟩
  intro j
  let Y := (U.stream hi P r hm hs j).toState
  exact ⟨hshape Y,⟨U.max_lower hi P r hm hs j,U.max_upper Y⟩,U.frontier_floor hi P r hm hs j⟩

end RitzPk.Completion.Public.PolynomialHistory.SeedGrid
