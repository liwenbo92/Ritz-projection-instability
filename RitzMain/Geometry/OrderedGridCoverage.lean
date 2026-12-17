import RitzMain.Geometry.CubeGridCoverage
import RitzMain.Geometry.OrderedGridVertices

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.OrderedRefinement
open AffineInterpolation
noncomputable section

theorem gridCellBasis_apply_coord {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (j : Fin d) :
    gridCellBasis n hn v σ k j = ((v j : ℝ) + chainVertex σ k j) / (n : ℝ) := by
  simp only [gridCellBasis_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    gridOrigin, div_eq_mul_inv]
  ring

theorem chosen_gridCellBasis_antitone {d : ℕ} (n : ℕ) (hn : 0 < n)
    (x : Fin d → ℝ) (hx : Antitone x) (k : Fin (d + 1)) :
    Antitone (gridCellBasis n hn (gridIndex n hn x)
      (antitonePermutation (gridFractionVector n x)) k) := by
  intro i j hij
  rw [gridCellBasis_apply_coord, gridCellBasis_apply_coord]
  exact div_le_div_of_nonneg_right (ordered_grid_chainVertex_antitone n hn x hx k hij)
    (Nat.cast_nonneg n)

def orderedCellAdmissible {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) : Prop :=
  ∀ k, gridCellBasis n hn v σ k ∈ orderedUnitSimplex (Equiv.refl (Fin d))

theorem chosen_gridCellBasis_admissible {d : ℕ} (n : ℕ) (hn : 0 < n)
    (x : Fin d → ℝ) (hx : x ∈ orderedUnitSimplex (Equiv.refl (Fin d))) :
    orderedCellAdmissible n hn (gridIndex n hn x)
      (antitonePermutation (gridFractionVector n x)) := by
  have hmono : Antitone x := by simpa only [Function.comp_def, Equiv.refl_apply] using hx.2
  intro k
  refine ⟨gridCellBasis_mem_unitCube n hn _ _ k, ?_⟩
  simpa only [Function.comp_def, Equiv.refl_apply] using chosen_gridCellBasis_antitone n hn x hmono k

theorem chosen_gridCell_contains {d : ℕ} (n : ℕ) (hn : 0 < n) (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) :
    x ∈ convexHull ℝ (range (gridCellBasis n hn (gridIndex n hn x)
      (antitonePermutation (gridFractionVector n x)))) := by
  have hf : gridFractionVector n x ∈ convexHull ℝ
      (range (chainBasis (antitonePermutation (gridFractionVector n x)))) := by
    rw [convexHull_chainBasis_eq_orderedUnitSimplex]
    exact ⟨gridFractionVector_bounds n hn x hx, antitone_comp_antitonePermutation _⟩
  change x ∈ convexHull ℝ (range (scaledTranslatedBasis
    (chainBasis (antitonePermutation (gridFractionVector n x)))
    (gridOrigin (gridIndex n hn x)) (n : ℝ)⁻¹ (gridScale_pos n hn)))
  rw [← homothetyAffine_image_convexHull]
  exact ⟨gridFractionVector n x, hf, grid_vector_reconstruction n hn x⟩

theorem ordered_gridCell_subset {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (hadm : orderedCellAdmissible n hn v σ) :
    convexHull ℝ (range (gridCellBasis n hn v σ)) ⊆ orderedUnitSimplex (Equiv.refl (Fin d)) := by
  apply convexHull_min _ (convex_orderedUnitSimplex _)
  rintro _ ⟨k, rfl⟩
  exact hadm k

theorem exists_ordered_gridCell_contains {d : ℕ} (n : ℕ) (hn : 0 < n) (x : Fin d → ℝ)
    (hx : x ∈ orderedUnitSimplex (Equiv.refl (Fin d))) :
    ∃ (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)),
      orderedCellAdmissible n hn v σ ∧ x ∈ convexHull ℝ (range (gridCellBasis n hn v σ)) := by
  exact ⟨gridIndex n hn x, antitonePermutation (gridFractionVector n x),
    chosen_gridCellBasis_admissible n hn x hx, chosen_gridCell_contains n hn x hx.1⟩

theorem iUnion_ordered_gridCells_eq {d : ℕ} (n : ℕ) (hn : 0 < n) :
    (⋃ (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (_ : orderedCellAdmissible n hn v σ),
      convexHull ℝ (range (gridCellBasis n hn v σ))) = orderedUnitSimplex (Equiv.refl (Fin d)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, σ, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hadm, hx⟩ := Set.mem_iUnion.mp hx
    exact ordered_gridCell_subset n hn v σ hadm hx
  · intro hx
    obtain ⟨v, σ, hadm, hmem⟩ := exists_ordered_gridCell_contains n hn x hx
    exact Set.mem_iUnion₂.mpr ⟨v, σ, Set.mem_iUnion.mpr ⟨hadm, hmem⟩⟩

end
end RitzMain.Geometry.OrderedRefinement
