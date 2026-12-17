import RitzMain.Geometry.GridReferenceComplex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
Coordinate deletion on the actual grid reference complexes.

The lower permutation is constructed by restricting the upper permutation to
the complements of the deleted position and coordinate. The prefix index map
is the actual `Fin.predAbove`, which collapses one edge and is surjective.
Thus vertex ranges, physical grid cells, and finite faces project correctly.
No converse ordered-face insertion or macro-face compatibility is asserted.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

def deleteCoordinate {d : ℕ} (r : Fin (d + 1)) (x : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun j => x (r.succAbove j)

/-- Delete the occurrence of `r` from the actual permutation sequence. -/
def deletePermutation {d : ℕ} (r : Fin (d + 1)) (σ : Equiv.Perm (Fin (d + 1))) :
    Equiv.Perm (Fin d) :=
  (finSuccAboveEquiv (σ.symm r)).trans
    ((σ.subtypeEquiv (p := fun i => i ≠ σ.symm r) (q := fun j => j ≠ r)
      (fun _ => by simp only [ne_eq, Equiv.apply_eq_iff_eq_symm_apply])).trans
        (finSuccAboveEquiv r).symm)

theorem deletePermutation_succAbove {d : ℕ} (r : Fin (d + 1))
    (σ : Equiv.Perm (Fin (d + 1))) (j : Fin d) :
    r.succAbove (deletePermutation r σ j) = σ ((σ.symm r).succAbove j) := by
  change ((finSuccAboveEquiv r) (deletePermutation r σ j)).val = _
  simp only [deletePermutation, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem deletePermutation_symm_succAbove {d : ℕ} (r : Fin (d + 1))
    (σ : Equiv.Perm (Fin (d + 1))) (j : Fin d) :
    σ.symm (r.succAbove j) = (σ.symm r).succAbove ((deletePermutation r σ).symm j) := by
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    congrArg σ.symm (deletePermutation_succAbove r σ ((deletePermutation r σ).symm j))

/-- The surviving coordinate ranks and the collapsed prefix lengths have
exactly the same strict-prefix test, including both endpoints. -/
theorem succAbove_val_lt_iff_lt_predAbove {d : ℕ} (p : Fin (d + 1))
    (j : Fin d) (k : Fin (d + 2)) :
    (p.succAbove j).val < k.val ↔ j.val < (p.predAbove k).val := by
  by_cases hj : j.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt p j hj]
    by_cases hk : p.castSucc < k
    · rw [Fin.predAbove_of_castSucc_lt p k hk]
      simp only [Fin.val_castSucc, Fin.val_pred]
      change j.val < p.val at hj
      change p.val < k.val at hk
      omega
    · rw [Fin.predAbove_of_le_castSucc p k (le_of_not_gt hk)]
      simp only [Fin.val_castSucc, Fin.coe_castPred]
  · rw [Fin.succAbove_of_le_castSucc p j (le_of_not_gt hj)]
    by_cases hk : p.castSucc < k
    · rw [Fin.predAbove_of_castSucc_lt p k hk]
      simp only [Fin.val_succ, Fin.val_pred]
      change ¬j.val < p.val at hj
      change p.val < k.val at hk
      omega
    · rw [Fin.predAbove_of_le_castSucc p k (le_of_not_gt hk)]
      simp only [Fin.val_succ, Fin.coe_castPred]
      change ¬j.val < p.val at hj
      change ¬p.val < k.val at hk
      omega

/-- The actual chain projection collapses exactly the deleted edge. -/
theorem deleteCoordinate_chainVertex {d : ℕ} (r : Fin (d + 1))
    (σ : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 2)) :
    deleteCoordinate r (chainVertex σ k) =
      chainVertex (deletePermutation r σ) ((σ.symm r).predAbove k) := by
  ext j
  simp only [deleteCoordinate, chainVertex]
  simp only [deletePermutation_symm_succAbove, succAbove_val_lt_iff_lt_predAbove]

/-- Deleting a physical coordinate gives the genuine lower grid-cell vertex
at the same resolution and with the projected integer base. -/
theorem deleteCoordinate_gridCellBasis {d : ℕ} (r : Fin (d + 1))
    (n : ℕ) (hn : 0 < n) (v : Fin (d + 1) → Fin n)
    (σ : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 2)) :
    deleteCoordinate r (gridCellBasis n hn v σ k) =
      gridCellBasis n hn (fun j => v (r.succAbove j)) (deletePermutation r σ)
        ((σ.symm r).predAbove k) := by
  ext j
  change gridCellBasis n hn v σ k (r.succAbove j) = _
  rw [gridCellBasis_apply_coord, gridCellBasis_apply_coord]
  have h := congrFun (deleteCoordinate_chainVertex r σ k) j
  change chainVertex σ k (r.succAbove j) = _ at h
  rw [h]

/-- The full projected vertex range equals a constructed lower cell's actual
vertex range; no lower permutation or lifting witness is assumed. -/
theorem deleteCoordinate_gridCellBasis_range {d : ℕ} (r : Fin (d + 1))
    (n : ℕ) (hn : 0 < n) (v : Fin (d + 1) → Fin n)
    (σ : Equiv.Perm (Fin (d + 1))) :
    deleteCoordinate r '' range (gridCellBasis n hn v σ) =
      range (gridCellBasis n hn (fun j => v (r.succAbove j)) (deletePermutation r σ)) := by
  ext x
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨(σ.symm r).predAbove k, (deleteCoordinate_gridCellBasis r n hn v σ k).symm⟩
  · rintro ⟨l, rfl⟩
    obtain ⟨k, hk⟩ := Fin.predAbove_surjective (σ.symm r) l
    refine ⟨gridCellBasis n hn v σ k, mem_range_self k, ?_⟩
    rw [deleteCoordinate_gridCellBasis, hk]

theorem deleteCoordinate_mem_orderedUnitSimplex {d : ℕ} (r : Fin (d + 1))
    (x : Fin (d + 1) → ℝ) (hx : x ∈ orderedUnitSimplex (Equiv.refl (Fin (d + 1)))) :
    deleteCoordinate r x ∈ orderedUnitSimplex (Equiv.refl (Fin d)) := by
  constructor
  · intro j
    exact hx.1 (r.succAbove j)
  · intro i j hij
    exact hx.2 ((Fin.strictMono_succAbove r).monotone hij)

theorem orderedCellAdmissible_deleteCoordinate {d : ℕ} (r : Fin (d + 1))
    (n : ℕ) (hn : 0 < n) (v : Fin (d + 1) → Fin n)
    (σ : Equiv.Perm (Fin (d + 1))) (hadm : orderedCellAdmissible n hn v σ) :
    orderedCellAdmissible n hn (fun j => v (r.succAbove j)) (deletePermutation r σ) := by
  intro l
  obtain ⟨k, hk⟩ := Fin.predAbove_surjective (σ.symm r) l
  have h := deleteCoordinate_mem_orderedUnitSimplex r _ (hadm k)
  rw [deleteCoordinate_gridCellBasis, hk] at h
  exact h

/-- Coordinate deletion preserves actual cube-complex faces, allowing the
one collapsed chain edge and the duplicate removal performed by finite image. -/
theorem deleteCoordinate_cubeGridReferenceComplex_face {d : ℕ} (r : Fin (d + 1))
    (n : ℕ) (hn : 0 < n) (s : Finset (Fin (d + 1) → ℝ))
    (hs : s ∈ (cubeGridReferenceComplex (d := d + 1) n hn).faces) :
    s.image (deleteCoordinate r) ∈ (cubeGridReferenceComplex (d := d) n hn).faces := by
  classical
  obtain ⟨hne, v, σ, hsub⟩ := (cubeGridReferenceComplex_mem_faces n hn s).mp hs
  apply (cubeGridReferenceComplex_mem_faces n hn _).mpr
  refine ⟨hne.image _, (fun j => v (r.succAbove j)), deletePermutation r σ, ?_⟩
  rw [Finset.coe_image, ← deleteCoordinate_gridCellBasis_range r n hn v σ]
  exact Set.image_mono hsub

/-- Coordinate deletion also preserves actual ordered-complex faces; the
projected containing cell is admissible by the proved vertex identities. -/
theorem deleteCoordinate_orderedGridReferenceComplex_face {d : ℕ} (r : Fin (d + 1))
    (n : ℕ) (hn : 0 < n) (s : Finset (Fin (d + 1) → ℝ))
    (hs : s ∈ (orderedGridReferenceComplex (d := d + 1) n hn).faces) :
    s.image (deleteCoordinate r) ∈ (orderedGridReferenceComplex (d := d) n hn).faces := by
  classical
  obtain ⟨hne, v, σ, hadm, hsub⟩ := (orderedGridReferenceComplex_mem_faces n hn s).mp hs
  apply (orderedGridReferenceComplex_mem_faces n hn _).mpr
  refine ⟨hne.image _, (fun j => v (r.succAbove j)), deletePermutation r σ,
    orderedCellAdmissible_deleteCoordinate r n hn v σ hadm, ?_⟩
  rw [Finset.coe_image, ← deleteCoordinate_gridCellBasis_range r n hn v σ]
  exact Set.image_mono hsub

end
end RitzMain.Geometry.OrderedRefinement
