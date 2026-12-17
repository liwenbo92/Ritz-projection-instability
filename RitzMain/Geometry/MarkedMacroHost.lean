import RitzMain.Geometry.MacroGridComplex

/-!
The actual distinguished corner cell in an ordered macro refinement.

Its zero integer base and identity coordinate permutation are constructed and
proved admissible. The resulting physical basis is exactly the scalar
homothety of the chosen macro about its first vertex, with ratio 1/n. This
identifies one actual grid cell; it makes no interior-domain or collar claim.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

/-- The actual zero integer base, including in dimension zero. -/
def zeroGridBase {d : ℕ} (n : ℕ) (hn : 0 < n) : Fin d → Fin n :=
  fun _ => ⟨0, hn⟩

@[simp] theorem zeroGridBase_val {d : ℕ} (n : ℕ) (hn : 0 < n) (j : Fin d) :
    (zeroGridBase n hn j).val = 0 := rfl

@[simp] theorem gridOrigin_zeroGridBase {d : ℕ} (n : ℕ) (hn : 0 < n) :
    gridOrigin (zeroGridBase (d := d) n hn) = 0 := by
  funext j
  simp [gridOrigin, zeroGridBase]

/-- The identity chain at the zero base is an actual retained ordered cell. -/
theorem orderedCellAdmissible_zeroGridBase {d : ℕ} (n : ℕ) (hn : 0 < n) :
    orderedCellAdmissible n hn (zeroGridBase (d := d) n hn) (Equiv.refl (Fin d)) := by
  apply (orderedCellAdmissible_iff_base_rank_order n hn _ _).mpr
  exact ⟨fun _ _ _ => le_rfl, fun _ _ hij _ => hij⟩

theorem markedMacroScale_pos (n : ℕ) (hn : 0 < n) : 0 < (n : ℝ)⁻¹ :=
  gridScale_pos n hn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- A chosen actual cell of the macro grid, with no marker witness as input. -/
def markedMacroCellBasis (b : AffineBasis (Fin (d + 1)) ℝ E) (n : ℕ) (hn : 0 < n) :
    AffineBasis (Fin (d + 1)) ℝ E :=
  macroGridCellBasis b n hn (zeroGridBase n hn) (Equiv.refl (Fin d))

/-- The marked vertices are the scalar homothetic copies of the macro vertices. -/
theorem markedMacroCellBasis_apply (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (k : Fin (d + 1)) :
    markedMacroCellBasis b n hn k = b 0 + (n : ℝ)⁻¹ • (b k - b 0) := by
  have hzero : macroReferenceMap b (0 : Fin d → ℝ) = b 0 := by
    simpa only [chainVertex_zero] using macroReferenceMap_chainVertex b (0 : Fin (d + 1))
  have hlin : (macroReferenceMap b).linear (chainVertex (Equiv.refl (Fin d)) k) =
      b k - b 0 := by
    simpa only [vsub_eq_sub, sub_zero, macroReferenceMap_chainVertex, hzero] using
      (macroReferenceMap b).linearMap_vsub (chainVertex (Equiv.refl (Fin d)) k) 0
  simp only [markedMacroCellBasis, macroGridCellBasis_apply, gridCellBasis_apply,
    gridOrigin_zeroGridBase, zero_add]
  calc
    macroReferenceMap b ((n : ℝ)⁻¹ • chainVertex (Equiv.refl (Fin d)) k) =
        (macroReferenceMap b).linear ((n : ℝ)⁻¹ • chainVertex (Equiv.refl (Fin d)) k) +
          macroReferenceMap b 0 := by
      simpa only [vadd_eq_add, add_zero] using
        (macroReferenceMap b).map_vadd (0 : Fin d → ℝ)
          ((n : ℝ)⁻¹ • chainVertex (Equiv.refl (Fin d)) k)
    _ = (n : ℝ)⁻¹ • (b k - b 0) + b 0 := by rw [map_smul, hlin, hzero]
    _ = _ := add_comm _ _

theorem markedMacroCellBasis_homothety (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (k : Fin (d + 1)) :
    markedMacroCellBasis b n hn k = AffineMap.homothety (b 0) (n : ℝ)⁻¹ (b k) := by
  rw [markedMacroCellBasis_apply, AffineMap.homothety_apply]
  exact add_comm _ _

theorem markedMacroCellBasis_range (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) :
    range (markedMacroCellBasis b n hn) =
      AffineMap.homothety (b 0) (n : ℝ)⁻¹ '' range b := by
  calc
    _ = range (fun k => AffineMap.homothety (b 0) (n : ℝ)⁻¹ (b k)) :=
      congrArg Set.range (funext (markedMacroCellBasis_homothety b n hn))
    _ = _ := Set.range_comp _ _

/-- Exact physical carrier identity, with the actual affine homothety. -/
theorem markedMacroCellBasis_carrier (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) :
    convexHull ℝ (range (markedMacroCellBasis b n hn)) =
      AffineMap.homothety (b 0) (n : ℝ)⁻¹ '' convexHull ℝ (range b) := by
  rw [markedMacroCellBasis_range, (AffineMap.homothety (b 0) (n : ℝ)⁻¹).image_convexHull]

theorem markedMacroCellBasis_sub (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (i j : Fin (d + 1)) :
    markedMacroCellBasis b n hn i - markedMacroCellBasis b n hn j =
      (n : ℝ)⁻¹ • (b i - b j) := by
  rw [markedMacroCellBasis_apply, markedMacroCellBasis_apply]
  module

theorem markedMacroCellBasis_norm_sub (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (i j : Fin (d + 1)) :
    ‖markedMacroCellBasis b n hn i - markedMacroCellBasis b n hn j‖ =
      (n : ℝ)⁻¹ * ‖b i - b j‖ := by
  rw [markedMacroCellBasis_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (markedMacroScale_pos n hn)]

theorem markedMacroCellBasis_dist (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (i j : Fin (d + 1)) :
    dist (markedMacroCellBasis b n hn i) (markedMacroCellBasis b n hn j) =
      (n : ℝ)⁻¹ * dist (b i) (b j) := by
  simpa only [dist_eq_norm] using markedMacroCellBasis_norm_sub b n hn i j

@[simp] theorem markedMacroCellBasis_one (b : AffineBasis (Fin (d + 1)) ℝ E) :
    markedMacroCellBasis b 1 (by omega) = b := by
  apply DFunLike.coe_injective
  funext i
  rw [markedMacroCellBasis_apply]
  simp

theorem markedMacroCellBasis_cell_mem_faces (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) :
    basisCellVertices (markedMacroCellBasis b n hn) ∈ (macroGridComplex b n hn).faces :=
  macroGridCellBasis_cell_mem_faces b n hn (zeroGridBase n hn) (Equiv.refl (Fin d))
    (orderedCellAdmissible_zeroGridBase n hn)

end
end RitzMain.Geometry.OrderedRefinement
