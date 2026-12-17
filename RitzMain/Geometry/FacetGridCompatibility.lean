import RitzMain.Geometry.FacetCellAdmissibility
import RitzMain.Geometry.FacetCoordinates
import RitzMain.Geometry.GridCoordinateInsertion

/-!
Exact facet compatibility for the actual ordered grid reference complexes.

Constructed admissible upper cells contain the affine images of all lower
vertices. Thus every lower face embeds as an upper face. Conversely, deletion
and its proved inverse on each facet recover every upper face on that facet.
These are finite-face equalities for every dimension and positive resolution,
not finite sample checks or an assumed macro-face gluing property.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

theorem leadingFacet_gridCellBasis {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (l : Fin (d + 1)) :
    leadingFacet (gridCellBasis n hn v σ l) =
      gridCellBasis n hn (leadingGridBase n hn v) (leadingGridPermutation σ) l.succ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnat : n - 1 + 1 = n := by omega
  have hreal : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hnat
  have h := gridCellBasis_insertPermutation_castSucc_section n hn
    (0 : Fin (d + 1)) 0 ⟨n - 1, by omega⟩ v σ l
  rw [leadingFacet_apply]
  simpa [leadingGridBase, leadingGridPermutation, hreal, ne_of_gt hnR] using h.symm

theorem trailingFacet_gridCellBasis {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (l : Fin (d + 1)) :
    trailingFacet (gridCellBasis n hn v σ l) =
      gridCellBasis n hn (trailingGridBase n hn v) (trailingGridPermutation σ) l.castSucc := by
  have hnot : ¬d < l.val := not_lt_of_ge (Nat.le_of_lt_succ l.isLt)
  have h := gridCellBasis_insertPermutation_succ_section n hn
    (Fin.last d) (Fin.last d) ⟨0, hn⟩ v σ l
  rw [trailingFacet_apply]
  simpa [trailingGridBase, trailingGridPermutation, hnot] using h.symm

theorem duplicateFacet_gridCellBasis {d : ℕ} (j : Fin d) (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (l : Fin (d + 1)) :
    duplicateFacet j (gridCellBasis n hn v σ l) =
      gridCellBasis n hn (duplicateGridBase j v) (duplicateGridPermutation j σ)
        ((σ.symm j).succ.castSucc.succAbove l) := by
  have htest : (σ.symm j).succ.val ≤ l.val ↔ (σ.symm j).val < l.val := by
    simp only [Fin.val_succ]
    omega
  have h := gridCellBasis_insertPermutation_castSucc_section n hn
    j.succ (σ.symm j).succ (v j) v σ l
  rw [duplicateFacet_apply, gridCellBasis_apply_coord]
  simpa only [duplicateGridBase, duplicateGridPermutation, htest, chainVertex] using h.symm

theorem leadingFacet_gridCellBasis_range_subset {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    leadingFacet '' range (gridCellBasis n hn v σ) ⊆
      range (gridCellBasis n hn (leadingGridBase n hn v) (leadingGridPermutation σ)) := by
  rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
  exact ⟨l.succ, (leadingFacet_gridCellBasis n hn v σ l).symm⟩

theorem trailingFacet_gridCellBasis_range_subset {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    trailingFacet '' range (gridCellBasis n hn v σ) ⊆
      range (gridCellBasis n hn (trailingGridBase n hn v) (trailingGridPermutation σ)) := by
  rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
  exact ⟨l.castSucc, (trailingFacet_gridCellBasis n hn v σ l).symm⟩

theorem duplicateFacet_gridCellBasis_range_subset {d : ℕ} (j : Fin d)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    duplicateFacet j '' range (gridCellBasis n hn v σ) ⊆
      range (gridCellBasis n hn (duplicateGridBase j v) (duplicateGridPermutation j σ)) := by
  rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
  exact ⟨(σ.symm j).succ.castSucc.succAbove l,
    (duplicateFacet_gridCellBasis j n hn v σ l).symm⟩

theorem leadingFacet_orderedGridReferenceComplex_face {d : ℕ} (n : ℕ) (hn : 0 < n)
    (s : Finset (Fin d → ℝ)) (hs : s ∈ (orderedGridReferenceComplex n hn).faces) :
    s.image leadingFacet ∈ (orderedGridReferenceComplex (d := d + 1) n hn).faces := by
  classical
  obtain ⟨hne, v, σ, hadm, hsub⟩ := (orderedGridReferenceComplex_mem_faces n hn s).mp hs
  apply (orderedGridReferenceComplex_mem_faces n hn _).mpr
  refine ⟨hne.image _, leadingGridBase n hn v, leadingGridPermutation σ,
    orderedCellAdmissible_leadingGridBase n hn v σ hadm, ?_⟩
  rw [Finset.coe_image]
  exact (Set.image_mono hsub).trans (leadingFacet_gridCellBasis_range_subset n hn v σ)

theorem trailingFacet_orderedGridReferenceComplex_face {d : ℕ} (n : ℕ) (hn : 0 < n)
    (s : Finset (Fin d → ℝ)) (hs : s ∈ (orderedGridReferenceComplex n hn).faces) :
    s.image trailingFacet ∈ (orderedGridReferenceComplex (d := d + 1) n hn).faces := by
  classical
  obtain ⟨hne, v, σ, hadm, hsub⟩ := (orderedGridReferenceComplex_mem_faces n hn s).mp hs
  apply (orderedGridReferenceComplex_mem_faces n hn _).mpr
  refine ⟨hne.image _, trailingGridBase n hn v, trailingGridPermutation σ,
    orderedCellAdmissible_trailingGridBase n hn v σ hadm, ?_⟩
  rw [Finset.coe_image]
  exact (Set.image_mono hsub).trans (trailingFacet_gridCellBasis_range_subset n hn v σ)

theorem duplicateFacet_orderedGridReferenceComplex_face {d : ℕ} (j : Fin d)
    (n : ℕ) (hn : 0 < n) (s : Finset (Fin d → ℝ))
    (hs : s ∈ (orderedGridReferenceComplex n hn).faces) :
    s.image (duplicateFacet j) ∈ (orderedGridReferenceComplex (d := d + 1) n hn).faces := by
  classical
  obtain ⟨hne, v, σ, hadm, hsub⟩ := (orderedGridReferenceComplex_mem_faces n hn s).mp hs
  apply (orderedGridReferenceComplex_mem_faces n hn _).mpr
  refine ⟨hne.image _, duplicateGridBase j v, duplicateGridPermutation j σ,
    orderedCellAdmissible_duplicateGridBase j n hn v σ hadm, ?_⟩
  rw [Finset.coe_image]
  exact (Set.image_mono hsub).trans (duplicateFacet_gridCellBasis_range_subset j n hn v σ)

theorem finset_image_image_eq_of_inverse_on {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (p : α → β) (f : β → α) (h : ∀ x ∈ s, f (p x) = x) :
    (s.image p).image f = s := by
  rw [Finset.image_image]
  calc
    s.image (f ∘ p) = s.image id := Finset.image_congr h
    _ = s := Finset.image_id

/-- All upper faces on the leading-one facet are exactly embedded lower faces. -/
theorem leadingFacet_orderedGridReferenceComplex_faces_iff {d : ℕ}
    (n : ℕ) (hn : 0 < n) (t : Finset (Fin (d + 1) → ℝ)) :
    (t ∈ (orderedGridReferenceComplex n hn).faces ∧ ∀ x ∈ t, x 0 = 1) ↔
      ∃ s : Finset (Fin d → ℝ), s ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = s.image leadingFacet := by
  classical
  constructor
  · rintro ⟨ht, hfacet⟩
    refine ⟨t.image (deleteCoordinate 0),
      deleteCoordinate_orderedGridReferenceComplex_face 0 n hn t ht, ?_⟩
    exact (finset_image_image_eq_of_inverse_on t (deleteCoordinate 0) leadingFacet
      (fun x hx => leadingFacet_deleteCoordinate x (hfacet x hx))).symm
  · rintro ⟨s, hs, rfl⟩
    refine ⟨leadingFacet_orderedGridReferenceComplex_face n hn s hs, ?_⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact leadingFacet_apply_zero y

/-- All upper faces on the trailing-zero facet are exactly embedded lower faces. -/
theorem trailingFacet_orderedGridReferenceComplex_faces_iff {d : ℕ}
    (n : ℕ) (hn : 0 < n) (t : Finset (Fin (d + 1) → ℝ)) :
    (t ∈ (orderedGridReferenceComplex n hn).faces ∧ ∀ x ∈ t, x (Fin.last d) = 0) ↔
      ∃ s : Finset (Fin d → ℝ), s ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = s.image trailingFacet := by
  classical
  constructor
  · rintro ⟨ht, hfacet⟩
    refine ⟨t.image (deleteCoordinate (Fin.last d)),
      deleteCoordinate_orderedGridReferenceComplex_face (Fin.last d) n hn t ht, ?_⟩
    exact (finset_image_image_eq_of_inverse_on t (deleteCoordinate (Fin.last d)) trailingFacet
      (fun x hx => trailingFacet_deleteCoordinate x (hfacet x hx))).symm
  · rintro ⟨s, hs, rfl⟩
    refine ⟨trailingFacet_orderedGridReferenceComplex_face n hn s hs, ?_⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact trailingFacet_apply_last y

/-- Identified adjacent coordinates introduce exactly the lower subdivision. -/
theorem duplicateFacet_orderedGridReferenceComplex_faces_iff {d : ℕ} (j : Fin d)
    (n : ℕ) (hn : 0 < n) (t : Finset (Fin (d + 1) → ℝ)) :
    (t ∈ (orderedGridReferenceComplex n hn).faces ∧
      ∀ x ∈ t, x j.castSucc = x j.succ) ↔
      ∃ s : Finset (Fin d → ℝ), s ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = s.image (duplicateFacet j) := by
  classical
  constructor
  · rintro ⟨ht, hfacet⟩
    refine ⟨t.image (deleteCoordinate j.succ),
      deleteCoordinate_orderedGridReferenceComplex_face j.succ n hn t ht, ?_⟩
    exact (finset_image_image_eq_of_inverse_on t (deleteCoordinate j.succ) (duplicateFacet j)
      (fun x hx => duplicateFacet_deleteCoordinate j x (hfacet x hx))).symm
  · rintro ⟨s, hs, rfl⟩
    refine ⟨duplicateFacet_orderedGridReferenceComplex_face j n hn s hs, ?_⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    simp

end
end RitzMain.Geometry.OrderedRefinement
