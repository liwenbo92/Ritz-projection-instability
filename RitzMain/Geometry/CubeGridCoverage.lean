import RitzMain.Geometry.ChainSimplexCoordinates
import RitzMain.Geometry.CoordinateOrdering
import RitzMain.Geometry.CubeGridCoordinates
import RitzMain.Geometry.InterpolationScaling

set_option autoImplicit false
open Set
open scoped NNReal

namespace RitzMain.Geometry.OrderedRefinement
open AffineInterpolation
noncomputable section

def unitCube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ j, 0 ≤ x j ∧ x j ≤ 1}

theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab j
  change 0 ≤ a * x j + b * y j ∧ a * x j + b * y j ≤ 1
  constructor
  · exact add_nonneg (mul_nonneg ha (hx j).1) (mul_nonneg hb (hy j).1)
  · calc
      _ ≤ a * 1 + b * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (hx j).2 ha)
        (mul_le_mul_of_nonneg_left (hy j).2 hb)
      _ = 1 := by simpa using hab

def homothetyAffine {d : ℕ} (v : Fin d → ℝ) (H : ℝ) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
  AffineMap.const ℝ (Fin d → ℝ) v + H • AffineMap.id ℝ (Fin d → ℝ)

@[simp] theorem homothetyAffine_apply {d : ℕ} (v : Fin d → ℝ) (H : ℝ) (x : Fin d → ℝ) :
    homothetyAffine v H x = v + H • x := rfl

theorem homothetyAffine_image_convexHull {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (v : Fin d → ℝ) (H : ℝ) (hH : 0 < H) :
    homothetyAffine v H '' convexHull ℝ (range b) =
      convexHull ℝ (range (scaledTranslatedBasis b v H hH)) := by
  rw [(homothetyAffine v H).image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨b i, mem_range_self i, by simp⟩

theorem gridScale_pos (n : ℕ) (hn : 0 < n) : 0 < (n : ℝ)⁻¹ := by positivity

def gridCellBasis {d : ℕ} (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n)
    (σ : Equiv.Perm (Fin d)) : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ) :=
  scaledTranslatedBasis (chainBasis σ) (gridOrigin v) (n : ℝ)⁻¹ (gridScale_pos n hn)

@[simp] theorem gridCellBasis_apply {d : ℕ} (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n)
    (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    gridCellBasis n hn v σ k = gridOrigin v + (n : ℝ)⁻¹ • chainVertex σ k := by
  simp [gridCellBasis]

theorem gridCellBasis_mem_unitCube {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    gridCellBasis n hn v σ k ∈ unitCube d := by
  intro j
  rw [gridCellBasis_apply]
  change 0 ≤ (v j : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ * chainVertex σ k j ∧
    (v j : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ * chainVertex σ k j ≤ 1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := (chainVertex_mem_orderedUnitSimplex σ k).1 j
  have hv : (v j : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (v j).isLt)
  constructor
  · exact add_nonneg (div_nonneg (Nat.cast_nonneg _) hnR.le)
      (mul_nonneg (inv_nonneg.mpr hnR.le) hb.1)
  · calc
      _ = ((v j : ℝ) + chainVertex σ k j) / (n : ℝ) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ 1 := (div_le_one hnR).2 (by linarith [hb.2])

theorem gridCell_subset_unitCube {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    convexHull ℝ (range (gridCellBasis n hn v σ)) ⊆ unitCube d := by
  apply convexHull_min _ (convex_unitCube d)
  rintro _ ⟨k, rfl⟩
  exact gridCellBasis_mem_unitCube n hn v σ k

theorem exists_gridCell_contains {d : ℕ} (n : ℕ) (hn : 0 < n) (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) :
    ∃ (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)),
      x ∈ convexHull ℝ (range (gridCellBasis n hn v σ)) := by
  let σ := antitonePermutation (gridFractionVector n x)
  have hf : gridFractionVector n x ∈ convexHull ℝ (range (chainBasis σ)) := by
    rw [convexHull_chainBasis_eq_orderedUnitSimplex]
    exact ⟨gridFractionVector_bounds n hn x hx, antitone_comp_antitonePermutation _⟩
  refine ⟨gridIndex n hn x, σ, ?_⟩
  change x ∈ convexHull ℝ (range (scaledTranslatedBasis (chainBasis σ)
    (gridOrigin (gridIndex n hn x)) (n : ℝ)⁻¹ (gridScale_pos n hn)))
  rw [← homothetyAffine_image_convexHull]
  refine ⟨gridFractionVector n x, hf, ?_⟩
  exact grid_vector_reconstruction n hn x

theorem iUnion_gridCells_eq_unitCube {d : ℕ} (n : ℕ) (hn : 0 < n) :
    (⋃ (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)),
      convexHull ℝ (range (gridCellBasis n hn v σ))) = unitCube d := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, σ, hx⟩ := Set.mem_iUnion₂.mp hx
    exact gridCell_subset_unitCube n hn v σ hx
  · intro hx
    obtain ⟨v, σ, hv⟩ := exists_gridCell_contains n hn x hx
    exact Set.mem_iUnion₂.mpr ⟨v, σ, hv⟩

end
end RitzMain.Geometry.OrderedRefinement
