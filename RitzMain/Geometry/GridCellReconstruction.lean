import RitzMain.Geometry.CubeGridCoverage

/-!
Local coordinates and actual barycentric reconstruction at an arbitrary grid
base. The base is not required to be the global floor selector of the point;
this retains shared-boundary points represented in different adjacent cubes.
Only the positive resolution is needed for inverse scaling and reconstruction.
-/

set_option autoImplicit false
open Set Finset
open scoped BigOperators

namespace RitzMain.Geometry.OrderedRefinement
open AffineInterpolation
noncomputable section

def localGridCoordinates {d n : ℕ} (v : Fin d → Fin n) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => (n : ℝ) * x j - (v j : ℝ)

theorem localGridCoordinates_homothety {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (y : Fin d → ℝ) :
    localGridCoordinates v (homothetyAffine (gridOrigin v) (n : ℝ)⁻¹ y) = y := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext j
  simp only [localGridCoordinates, homothetyAffine_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, gridOrigin]
  field_simp [hne]
  <;> ring

theorem grid_reconstruction_at_base {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (x : Fin d → ℝ) :
    homothetyAffine (gridOrigin v) (n : ℝ)⁻¹ (localGridCoordinates v x) = x := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext j
  simp only [localGridCoordinates, homothetyAffine_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, gridOrigin]
  field_simp [hne]
  <;> ring

theorem mem_gridCell_iff_localOrdered {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    x ∈ convexHull ℝ (range (gridCellBasis n hn v σ)) ↔
      localGridCoordinates v x ∈ orderedUnitSimplex σ := by
  change x ∈ convexHull ℝ (range (scaledTranslatedBasis (chainBasis σ)
    (gridOrigin v) (n : ℝ)⁻¹ (gridScale_pos n hn))) ↔ _
  rw [← homothetyAffine_image_convexHull]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [← hxy, localGridCoordinates_homothety n hn v y]
    exact convexHull_chainVertex_subset_orderedUnitSimplex σ hy
  · intro hx
    refine ⟨localGridCoordinates v x, ?_, grid_reconstruction_at_base n hn v x⟩
    rw [convexHull_chainBasis_eq_orderedUnitSimplex]
    exact hx

theorem localGridCoordinates_frame_eq {d n : ℕ} (v w : Fin d → Fin n)
    (x : Fin d → ℝ) (j : Fin d) :
    (v j : ℝ) + localGridCoordinates v x j = (w j : ℝ) + localGridCoordinates w x j := by
  simp only [localGridCoordinates]
  ring

theorem grid_coordinateWeight_nonneg {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ)
    (hx : x ∈ convexHull ℝ (range (gridCellBasis n hn v σ))) (k : Fin (d + 1)) :
    0 ≤ coordinateWeight σ (localGridCoordinates v x) k := by
  have hl := (mem_gridCell_iff_localOrdered n hn v σ x).mp hx
  exact coordinateWeight_nonneg σ _ hl.1 hl.2 k

theorem grid_coordinateWeight_sum {d : ℕ} (n : ℕ) (v : Fin d → Fin n)
    (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    ∑ k, coordinateWeight σ (localGridCoordinates v x) k = 1 :=
  coordinateWeight_sum σ _

theorem grid_coordinateWeight_reconstruction {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    ∑ k, coordinateWeight σ (localGridCoordinates v x) k • gridCellBasis n hn v σ k = x := by
  let y := localGridCoordinates v x
  have hsum := coordinateWeight_sum σ y
  have hrec := coordinateWeight_chainVertex_sum σ y
  ext j
  have hrecj := congrFun hrec j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrecj
  change (∑ k, coordinateWeight σ y k • gridCellBasis n hn v σ k) j = x j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gridCellBasis_apply,
    Pi.add_apply, gridOrigin]
  calc
    _ = ∑ k, (coordinateWeight σ y k * ((v j : ℝ) / (n : ℝ)) +
        (n : ℝ)⁻¹ * (coordinateWeight σ y k * chainVertex σ k j)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (∑ k, coordinateWeight σ y k) * ((v j : ℝ) / (n : ℝ)) +
        (n : ℝ)⁻¹ * (∑ k, coordinateWeight σ y k * chainVertex σ k j) := by
      simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ = (v j : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ * y j := by rw [hsum, hrecj, one_mul]
    _ = x j := by
      exact congrFun (grid_reconstruction_at_base n hn v x) j

end
end RitzMain.Geometry.OrderedRefinement
