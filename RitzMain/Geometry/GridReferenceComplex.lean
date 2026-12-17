import RitzMain.Geometry.CrossCubeIntersection
import RitzMain.Geometry.SimplicialComplexFromBases

/-!
Actual finite geometric reference complexes for the closed cube and the natural
cumulative-coordinate simplex. Their maximal-cell intersection proofs are the
constructed cross-cube theorem; no compatibility oracle is supplied. Faces are
literal nonempty finite subsets of the actual grid-cell vertex ranges.
Compatibility under ordered-face maps between macro simplices is separate.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

abbrev GridCellLabel (d n : ℕ) := (Fin d → Fin n) × Equiv.Perm (Fin d)

def gridBases {d : ℕ} (n : ℕ) (hn : 0 < n) :
    GridCellLabel d n → AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ) :=
  fun q => gridCellBasis n hn q.1 q.2

theorem gridBases_inter {d : ℕ} (n : ℕ) (hn : 0 < n) (q r : GridCellLabel d n) :
    convexHull ℝ (range (gridBases n hn q)) ∩ convexHull ℝ (range (gridBases n hn r)) =
      convexHull ℝ (range (gridBases n hn q) ∩ range (gridBases n hn r)) :=
  convexHull_gridCellBasis_inter n hn q.1 r.1 q.2 r.2

def cubeGridReferenceComplex {d : ℕ} (n : ℕ) (hn : 0 < n) :
    _root_.Geometry.SimplicialComplex ℝ (Fin d → ℝ) :=
  simplicialComplexFromBases (gridBases n hn) (gridBases_inter n hn)

theorem cubeGridReferenceComplex_mem_faces {d : ℕ} (n : ℕ) (hn : 0 < n)
    (s : Finset (Fin d → ℝ)) :
    s ∈ (cubeGridReferenceComplex (d := d) n hn).faces ↔
      s.Nonempty ∧ ∃ (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)),
        (s : Set (Fin d → ℝ)) ⊆ range (gridCellBasis n hn v σ) := by
  rw [cubeGridReferenceComplex, simplicialComplexFromBases_mem_faces]
  simp only [GridCellLabel, gridBases, Prod.exists]

theorem cubeGridReferenceComplex_space {d : ℕ} (n : ℕ) (hn : 0 < n) :
    (cubeGridReferenceComplex (d := d) n hn).space = unitCube d := by
  rw [cubeGridReferenceComplex, simplicialComplexFromBases_space]
  calc
    _ = (⋃ (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)),
        convexHull ℝ (range (gridCellBasis n hn v σ))) := by
      ext x
      simp only [GridCellLabel, gridBases, Set.mem_iUnion, Prod.exists]
    _ = unitCube d := iUnion_gridCells_eq_unitCube n hn

theorem cubeGridReferenceComplex_finite_faces {d : ℕ} (n : ℕ) (hn : 0 < n) :
    (cubeGridReferenceComplex (d := d) n hn).faces.Finite :=
  simplicialComplexFromBases_finite_faces (gridBases n hn) (gridBases_inter n hn)

def OrderedGridCellLabel (d n : ℕ) (hn : 0 < n) :=
  {q : GridCellLabel d n // orderedCellAdmissible n hn q.1 q.2}

def orderedGridReferenceComplex {d : ℕ} (n : ℕ) (hn : 0 < n) :
    _root_.Geometry.SimplicialComplex ℝ (Fin d → ℝ) :=
  simplicialComplexFromBases
    (fun q : OrderedGridCellLabel d n hn => gridBases n hn q.val)
    (fun q r => gridBases_inter n hn q.val r.val)

theorem orderedGridReferenceComplex_mem_faces {d : ℕ} (n : ℕ) (hn : 0 < n)
    (s : Finset (Fin d → ℝ)) :
    s ∈ (orderedGridReferenceComplex (d := d) n hn).faces ↔
      s.Nonempty ∧ ∃ (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)),
        orderedCellAdmissible n hn v σ ∧ (s : Set (Fin d → ℝ)) ⊆ range (gridCellBasis n hn v σ) := by
  rw [orderedGridReferenceComplex, simplicialComplexFromBases_mem_faces]
  simp only [OrderedGridCellLabel, GridCellLabel, gridBases, Subtype.exists, Prod.exists, exists_prop]

theorem orderedGridReferenceComplex_space {d : ℕ} (n : ℕ) (hn : 0 < n) :
    (orderedGridReferenceComplex (d := d) n hn).space = orderedUnitSimplex (Equiv.refl (Fin d)) := by
  rw [orderedGridReferenceComplex, simplicialComplexFromBases_space]
  calc
    _ = (⋃ (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (_ : orderedCellAdmissible n hn v σ),
        convexHull ℝ (range (gridCellBasis n hn v σ))) := by
      ext x
      simp only [OrderedGridCellLabel, GridCellLabel, gridBases, Set.mem_iUnion,
        Subtype.exists, Prod.exists]
    _ = _ := iUnion_ordered_gridCells_eq n hn

theorem orderedGridReferenceComplex_finite_faces {d : ℕ} (n : ℕ) (hn : 0 < n) :
    (orderedGridReferenceComplex (d := d) n hn).faces.Finite := by
  classical
  letI : Fintype (OrderedGridCellLabel d n hn) := by
    unfold OrderedGridCellLabel
    exact Fintype.ofFinite _
  exact simplicialComplexFromBases_finite_faces
    (fun q : OrderedGridCellLabel d n hn => gridBases n hn q.val)
    (fun q r => gridBases_inter n hn q.val r.val)

theorem orderedGridReferenceComplex_cell_mem_faces {d : ℕ} (n : ℕ) (hn : 0 < n)
    (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (hadm : orderedCellAdmissible n hn v σ) :
    basisCellVertices (gridCellBasis n hn v σ) ∈ (orderedGridReferenceComplex (d := d) n hn).faces := by
  apply (orderedGridReferenceComplex_mem_faces n hn _).mpr
  refine ⟨basisCellVertices_nonempty _, v, σ, hadm, ?_⟩
  rw [coe_basisCellVertices]

end
end RitzMain.Geometry.OrderedRefinement
