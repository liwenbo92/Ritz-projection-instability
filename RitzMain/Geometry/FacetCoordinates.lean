import RitzMain.Geometry.CoordinateInsertion
import RitzMain.Geometry.GridCoordinateProjection

/-!
The actual affine embeddings of each facet of the ordered reference simplex.

They insert a leading one, a trailing zero, or repeat a coordinate immediately
after it. Coordinate deletion is a left inverse on the entire lower space and
a right inverse on the specified upper facet. The exact simplex image formulas
include dimension zero. No refinement compatibility is assumed or concluded.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

theorem deleteCoordinate_insertCoordinateAffine {d : ℕ} (r : Fin (d + 1))
    (a : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) :
    deleteCoordinate r (insertCoordinateAffine r a x) = x := by
  ext j
  simp [deleteCoordinate]

theorem insertCoordinateAffine_deleteCoordinate {d : ℕ} (r : Fin (d + 1))
    (a : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin (d + 1) → ℝ)
    (ha : a (deleteCoordinate r x) = x r) :
    insertCoordinateAffine r a (deleteCoordinate r x) = x := by
  ext i
  induction i using r.succAboveCases <;> simp [deleteCoordinate, ha]

theorem insertCoordinateAffine_injective {d : ℕ} (r : Fin (d + 1))
    (a : (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Function.Injective (insertCoordinateAffine r a) := by
  intro x y h
  have hd := congrArg (deleteCoordinate r) h
  simpa only [deleteCoordinate_insertCoordinateAffine] using hd

theorem insertCoordinateAffine_mem_unitCube {d : ℕ} (r : Fin (d + 1))
    (a : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) (hx : x ∈ unitCube d)
    (ha : 0 ≤ a x ∧ a x ≤ 1) :
    insertCoordinateAffine r a x ∈ unitCube (d + 1) := by
  intro i
  induction i using r.succAboveCases with
  | x => simpa only [insertCoordinateAffine_apply_inserted] using ha
  | p j => simpa only [insertCoordinateAffine_apply_succAbove] using hx j

@[simp] theorem leadingFacet_apply_zero {d : ℕ} (x : Fin d → ℝ) :
    leadingFacet x (0 : Fin (d + 1)) = 1 := by simp [leadingFacet]

@[simp] theorem trailingFacet_apply_last {d : ℕ} (x : Fin d → ℝ) :
    trailingFacet x (Fin.last d) = 0 := by simp [trailingFacet]

@[simp] theorem duplicateFacet_apply_castSucc {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    duplicateFacet j x j.castSucc = x j := by
  unfold duplicateFacet
  rw [← Fin.succAbove_succ_self j]
  exact insertCoordinateAffine_apply_succAbove j.succ (LinearMap.proj j).toAffineMap x j

@[simp] theorem duplicateFacet_apply_succ {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    duplicateFacet j x j.succ = x j := by simp [duplicateFacet]

theorem leadingFacet_mem_orderedUnitSimplex {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ orderedUnitSimplex (Equiv.refl (Fin d))) :
    leadingFacet x ∈ orderedUnitSimplex (Equiv.refl (Fin (d + 1))) := by
  refine ⟨insertCoordinateAffine_mem_unitCube _ _ x hx.1 (by simp), ?_⟩
  change Antitone (leadingFacet x)
  rw [leadingFacet_apply]
  apply antitone_insertNth_zero _ _
  · simpa only [Function.comp_def, Equiv.refl_apply] using hx.2
  · exact fun i => (hx.1 i).2

theorem trailingFacet_mem_orderedUnitSimplex {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ orderedUnitSimplex (Equiv.refl (Fin d))) :
    trailingFacet x ∈ orderedUnitSimplex (Equiv.refl (Fin (d + 1))) := by
  refine ⟨insertCoordinateAffine_mem_unitCube _ _ x hx.1 (by simp), ?_⟩
  change Antitone (trailingFacet x)
  rw [trailingFacet_apply]
  apply antitone_insertNth_last _ _
  · simpa only [Function.comp_def, Equiv.refl_apply] using hx.2
  · exact fun i => (hx.1 i).1

theorem duplicateFacet_mem_orderedUnitSimplex {d : ℕ} (j : Fin d) (x : Fin d → ℝ)
    (hx : x ∈ orderedUnitSimplex (Equiv.refl (Fin d))) :
    duplicateFacet j x ∈ orderedUnitSimplex (Equiv.refl (Fin (d + 1))) := by
  refine ⟨insertCoordinateAffine_mem_unitCube _ _ x hx.1 (hx.1 j), ?_⟩
  change Antitone (duplicateFacet j x)
  rw [duplicateFacet_apply]
  apply antitone_insertNth_duplicate
  simpa only [Function.comp_def, Equiv.refl_apply] using hx.2

@[simp] theorem deleteCoordinate_leadingFacet {d : ℕ} (x : Fin d → ℝ) :
    deleteCoordinate 0 (leadingFacet x) = x :=
  deleteCoordinate_insertCoordinateAffine _ _ _

@[simp] theorem deleteCoordinate_trailingFacet {d : ℕ} (x : Fin d → ℝ) :
    deleteCoordinate (Fin.last d) (trailingFacet x) = x :=
  deleteCoordinate_insertCoordinateAffine _ _ _

@[simp] theorem deleteCoordinate_duplicateFacet {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    deleteCoordinate j.succ (duplicateFacet j x) = x :=
  deleteCoordinate_insertCoordinateAffine _ _ _

theorem leadingFacet_deleteCoordinate {d : ℕ} (x : Fin (d + 1) → ℝ)
    (hx : x 0 = 1) : leadingFacet (deleteCoordinate 0 x) = x := by
  apply insertCoordinateAffine_deleteCoordinate
  simpa only [AffineMap.const_apply] using hx.symm

theorem trailingFacet_deleteCoordinate {d : ℕ} (x : Fin (d + 1) → ℝ)
    (hx : x (Fin.last d) = 0) :
    trailingFacet (deleteCoordinate (Fin.last d) x) = x := by
  apply insertCoordinateAffine_deleteCoordinate
  simpa only [AffineMap.const_apply] using hx.symm

theorem duplicateFacet_deleteCoordinate {d : ℕ} (j : Fin d) (x : Fin (d + 1) → ℝ)
    (hx : x j.castSucc = x j.succ) :
    duplicateFacet j (deleteCoordinate j.succ x) = x := by
  apply insertCoordinateAffine_deleteCoordinate
  simpa only [LinearMap.coe_toAffineMap, LinearMap.proj_apply, deleteCoordinate,
    Fin.succAbove_succ_self] using hx

theorem leadingFacet_image_orderedUnitSimplex {d : ℕ} :
    leadingFacet '' orderedUnitSimplex (Equiv.refl (Fin d)) =
      {x | x ∈ orderedUnitSimplex (Equiv.refl (Fin (d + 1))) ∧ x 0 = 1} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨leadingFacet_mem_orderedUnitSimplex y hy, leadingFacet_apply_zero y⟩
  · rintro ⟨hx, heq⟩
    exact ⟨deleteCoordinate 0 x, deleteCoordinate_mem_orderedUnitSimplex 0 x hx,
      leadingFacet_deleteCoordinate x heq⟩

theorem trailingFacet_image_orderedUnitSimplex {d : ℕ} :
    trailingFacet '' orderedUnitSimplex (Equiv.refl (Fin d)) =
      {x | x ∈ orderedUnitSimplex (Equiv.refl (Fin (d + 1))) ∧ x (Fin.last d) = 0} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨trailingFacet_mem_orderedUnitSimplex y hy, trailingFacet_apply_last y⟩
  · rintro ⟨hx, heq⟩
    exact ⟨deleteCoordinate (Fin.last d) x,
      deleteCoordinate_mem_orderedUnitSimplex (Fin.last d) x hx,
      trailingFacet_deleteCoordinate x heq⟩

theorem duplicateFacet_image_orderedUnitSimplex {d : ℕ} (j : Fin d) :
    duplicateFacet j '' orderedUnitSimplex (Equiv.refl (Fin d)) =
      {x | x ∈ orderedUnitSimplex (Equiv.refl (Fin (d + 1))) ∧
        x j.castSucc = x j.succ} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨duplicateFacet_mem_orderedUnitSimplex j y hy, by simp⟩
  · rintro ⟨hx, heq⟩
    exact ⟨deleteCoordinate j.succ x,
      deleteCoordinate_mem_orderedUnitSimplex j.succ x hx,
      duplicateFacet_deleteCoordinate j x heq⟩

end
end RitzMain.Geometry.OrderedRefinement
