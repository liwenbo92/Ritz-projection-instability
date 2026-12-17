import RitzMain.Geometry.FacetGridCompatibility

/-!
Canonical facets of the ordered reference simplex, indexed by the omitted
ordered vertex. The actual affine map inserts a leading one, a trailing zero,
or repeats an adjacent coordinate. It has the expected chain-vertex formula,
is injective, and identifies the lower grid complex with exactly the upper
faces whose vertices lie in its ambient affine range.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

def orderedFacet {d : ℕ} (r : Fin (d + 2)) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) :=
  Fin.cases leadingFacet (fun s => Fin.lastCases trailingFacet (fun j => duplicateFacet j) s) r

@[simp] theorem orderedFacet_zero {d : ℕ} :
    orderedFacet (0 : Fin (d + 2)) = leadingFacet := rfl

@[simp] theorem orderedFacet_last {d : ℕ} :
    orderedFacet (Fin.last (d + 1)) = trailingFacet := by
  rw [← Fin.succ_last]
  simp only [orderedFacet, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem orderedFacet_duplicate {d : ℕ} (j : Fin d) :
    orderedFacet j.castSucc.succ = duplicateFacet j := by
  simp [orderedFacet]

@[simp] theorem insertPermutation_same_refl {d : ℕ} (r : Fin (d + 1)) :
    insertPermutation r r (Equiv.refl (Fin d)) = Equiv.refl (Fin (d + 1)) := by
  symm
  exact insertPermutation_unique r r (Equiv.refl _) (Equiv.refl _) rfl (fun _ => rfl)

/-- The facet indexed by `r` omits exactly the `r`th natural chain vertex. -/
theorem orderedFacet_chainVertex {d : ℕ} (r : Fin (d + 2)) (l : Fin (d + 1)) :
    orderedFacet r (chainVertex (Equiv.refl (Fin d)) l) =
      chainVertex (Equiv.refl (Fin (d + 1))) (r.succAbove l) := by
  induction r using Fin.cases with
  | zero =>
    rw [orderedFacet_zero, leadingFacet_apply]
    have h := chainVertex_insertPermutation_castSucc_section
      (0 : Fin (d + 1)) 0 (Equiv.refl (Fin d)) l
    simpa using h.symm
  | succ r =>
    induction r using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, orderedFacet_last, trailingFacet_apply]
      have hnot : ¬d < l.val := not_lt_of_ge (Nat.le_of_lt_succ l.isLt)
      have h := chainVertex_insertPermutation_succ_section
        (Fin.last d) (Fin.last d) (Equiv.refl (Fin d)) l
      simpa [hnot] using h.symm
    | cast j =>
      rw [orderedFacet_duplicate, duplicateFacet_apply]
      have htest : j.succ.val ≤ l.val ↔ j.val < l.val := by
        simp only [Fin.val_succ]
        omega
      have h := chainVertex_insertPermutation_castSucc_section
        j.succ j.succ (Equiv.refl (Fin d)) l
      have hi : (if j.succ.val ≤ l.val then (1 : ℝ) else 0) =
          chainVertex (Equiv.refl (Fin d)) l j := by
        by_cases hjl : j.val < l.val
        · simp [chainVertex, htest, hjl]
        · simp [chainVertex, htest, hjl]
      rw [insertPermutation_same_refl, hi, Fin.castSucc_succ] at h
      exact h.symm

theorem orderedFacet_injective {d : ℕ} (r : Fin (d + 2)) :
    Function.Injective (orderedFacet r) := by
  induction r using Fin.cases with
  | zero =>
    rw [orderedFacet_zero]
    exact insertCoordinateAffine_injective _ _
  | succ r =>
    induction r using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, orderedFacet_last]
      exact insertCoordinateAffine_injective _ _
    | cast j =>
      rw [orderedFacet_duplicate]
      exact insertCoordinateAffine_injective _ _

theorem mem_range_leadingFacet_iff {d : ℕ} (x : Fin (d + 1) → ℝ) :
    x ∈ range (leadingFacet (d := d)) ↔ x 0 = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact leadingFacet_apply_zero y
  · intro hx
    exact ⟨deleteCoordinate 0 x, leadingFacet_deleteCoordinate x hx⟩

theorem mem_range_trailingFacet_iff {d : ℕ} (x : Fin (d + 1) → ℝ) :
    x ∈ range (trailingFacet (d := d)) ↔ x (Fin.last d) = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact trailingFacet_apply_last y
  · intro hx
    exact ⟨deleteCoordinate (Fin.last d) x, trailingFacet_deleteCoordinate x hx⟩

theorem mem_range_duplicateFacet_iff {d : ℕ} (j : Fin d) (x : Fin (d + 1) → ℝ) :
    x ∈ range (duplicateFacet j) ↔ x j.castSucc = x j.succ := by
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro hx
    exact ⟨deleteCoordinate j.succ x, duplicateFacet_deleteCoordinate j x hx⟩

/-- Upper faces in the actual affine range of a canonical facet are exactly
the finite images of lower faces, at every positive grid resolution. -/
theorem orderedFacet_orderedGridReferenceComplex_faces_iff {d : ℕ}
    (r : Fin (d + 2)) (n : ℕ) (hn : 0 < n) (t : Finset (Fin (d + 1) → ℝ)) :
    (t ∈ (orderedGridReferenceComplex (d := d + 1) n hn).faces ∧
      ∀ x ∈ t, x ∈ range (orderedFacet r)) ↔
      ∃ s : Finset (Fin d → ℝ), s ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = s.image (orderedFacet r) := by
  classical
  induction r using Fin.cases with
  | zero =>
    simpa only [orderedFacet_zero, mem_range_leadingFacet_iff] using
      leadingFacet_orderedGridReferenceComplex_faces_iff n hn t
  | succ r =>
    induction r using Fin.lastCases with
    | last =>
      simpa only [Fin.succ_last, orderedFacet_last, mem_range_trailingFacet_iff] using
        trailingFacet_orderedGridReferenceComplex_faces_iff n hn t
    | cast j =>
      simpa only [orderedFacet_duplicate, mem_range_duplicateFacet_iff] using
        duplicateFacet_orderedGridReferenceComplex_faces_iff j n hn t

theorem orderedFacet_orderedGridReferenceComplex_face {d : ℕ}
    (r : Fin (d + 2)) (n : ℕ) (hn : 0 < n) (s : Finset (Fin d → ℝ))
    (hs : s ∈ (orderedGridReferenceComplex n hn).faces) :
    s.image (orderedFacet r) ∈ (orderedGridReferenceComplex (d := d + 1) n hn).faces := by
  classical
  exact ((orderedFacet_orderedGridReferenceComplex_faces_iff r n hn _).mpr ⟨s, hs, rfl⟩).1

end
end RitzMain.Geometry.OrderedRefinement
