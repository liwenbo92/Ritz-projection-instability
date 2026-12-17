import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
Actual affine coordinate insertions for the three ordered-simplex facet types.

The first map inserts the constant one, the last inserts zero, and an interior
map repeats the indicated coordinate immediately after it. General tuple-order
lemmas record exactly why these operations preserve antitonicity. These are
coordinate maps, not an assumed face compatibility property of a refinement.
-/

set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement

theorem antitone_insertNth {d : ℕ} {α : Type*} [Preorder α]
    (r : Fin (d + 1)) (a : α) (v : Fin d → α) (hv : Antitone v)
    (hleft : ∀ i, r.succAbove i ≤ r → a ≤ v i)
    (hright : ∀ i, r ≤ r.succAbove i → v i ≤ a) :
    Antitone (r.insertNth a v) := by
  intro i j hij
  induction i using r.succAboveCases with
  | x =>
    induction j using r.succAboveCases with
    | x => exact le_rfl
    | p j => simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        using hright j hij
  | p i =>
    induction j using r.succAboveCases with
    | x => simpa only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        using hleft i hij
    | p j =>
      simpa only [Fin.insertNth_apply_succAbove] using
        hv ((Fin.succAbove_le_succAbove_iff).mp hij)

theorem antitone_insertNth_zero {d : ℕ} {α : Type*} [Preorder α]
    (a : α) (v : Fin d → α) (hv : Antitone v) (ha : ∀ i, v i ≤ a) :
    Antitone ((0 : Fin (d + 1)).insertNth a v) := by
  apply antitone_insertNth _ _ _ hv
  · intro i hi
    have hbad : i.val + 1 ≤ 0 := hi
    omega
  · intro i _
    exact ha i

theorem antitone_insertNth_last {d : ℕ} {α : Type*} [Preorder α]
    (a : α) (v : Fin d → α) (hv : Antitone v) (ha : ∀ i, a ≤ v i) :
    Antitone ((Fin.last d).insertNth a v) := by
  apply antitone_insertNth _ _ _ hv
  · intro i _
    exact ha i
  · intro i hi
    have hbad : d ≤ i.val := by simpa only [Fin.succAbove_last, Fin.val_last,
      Fin.val_castSucc, Fin.le_iff_val_le_val] using hi
    omega

theorem antitone_insertNth_duplicate {d : ℕ} {α : Type*} [Preorder α]
    (j : Fin d) (v : Fin d → α) (hv : Antitone v) :
    Antitone (j.succ.insertNth (v j) v) := by
  apply antitone_insertNth _ _ _ hv
  · intro i hi
    have hlt : j.succ.succAbove i < j.succ :=
      lt_of_le_of_ne hi (Fin.succAbove_ne _ _)
    have his : i.succ ≤ j.succ := (Fin.succAbove_lt_iff_succ_le _ _).mp hlt
    exact hv (Fin.succ_le_succ_iff.mp his)
  · intro i hi
    have hlt : j.succ < j.succ.succAbove i :=
      lt_of_le_of_ne hi (Ne.symm (Fin.succAbove_ne _ _))
    have hji : j.succ ≤ i.castSucc := (Fin.lt_succAbove_iff_le_castSucc _ _).mp hlt
    have hval : j.val ≤ i.val := by
      have h := hji
      change j.val + 1 ≤ i.val at h
      omega
    exact hv hval

/-- Insert an affine scalar coordinate into the unchanged old coordinates. -/
def insertCoordinateAffine {d : ℕ} (r : Fin (d + 1))
    (a : (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) :=
  AffineMap.pi (r.insertNth a (fun j => (LinearMap.proj j).toAffineMap))

@[simp] theorem insertCoordinateAffine_apply_inserted {d : ℕ} (r : Fin (d + 1))
    (a : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) :
    insertCoordinateAffine r a x r = a x := by
  simp [insertCoordinateAffine]

@[simp] theorem insertCoordinateAffine_apply_succAbove {d : ℕ} (r : Fin (d + 1))
    (a : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) (i : Fin d) :
    insertCoordinateAffine r a x (r.succAbove i) = x i := by
  simp [insertCoordinateAffine]

theorem insertCoordinateAffine_apply {d : ℕ} (r : Fin (d + 1))
    (a : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) :
    insertCoordinateAffine r a x = r.insertNth (a x) x := by
  ext i
  induction i using r.succAboveCases <;> simp

def leadingFacet {d : ℕ} : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) :=
  insertCoordinateAffine 0 (AffineMap.const ℝ (Fin d → ℝ) 1)

def trailingFacet {d : ℕ} : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) :=
  insertCoordinateAffine (Fin.last d) (AffineMap.const ℝ (Fin d → ℝ) 0)

def duplicateFacet {d : ℕ} (j : Fin d) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) :=
  insertCoordinateAffine j.succ (LinearMap.proj j).toAffineMap

theorem leadingFacet_apply {d : ℕ} (x : Fin d → ℝ) :
    leadingFacet x = (0 : Fin (d + 1)).insertNth 1 x :=
  insertCoordinateAffine_apply _ _ _

theorem trailingFacet_apply {d : ℕ} (x : Fin d → ℝ) :
    trailingFacet x = (Fin.last d).insertNth 0 x :=
  insertCoordinateAffine_apply _ _ _

theorem duplicateFacet_apply {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    duplicateFacet j x = j.succ.insertNth (x j) x :=
  insertCoordinateAffine_apply _ _ _

end RitzMain.Geometry.OrderedRefinement
