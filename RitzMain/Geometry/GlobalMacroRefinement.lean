import RitzMain.Geometry.CrossMacroIntersections
import RitzMain.Geometry.OrderedMacroBases
import RitzMain.Geometry.MacroGridShape
import RitzMain.Geometry.MarkedMacroHost

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- The actual physical full-cell family, after the one global macro ordering. -/
def globallyRefinedBases (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) :
    (κ × OrderedGridCellLabel d n hn) → AffineBasis (Fin (d + 1)) ℝ E :=
  fun q => macroGridBases (globallyOrderedBases bases q.1) n hn q.2

theorem globallyRefinedBases_inter
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (hmacro : ∀ q r, convexHull ℝ (range (bases q)) ∩ convexHull ℝ (range (bases r)) =
      convexHull ℝ (range (bases q) ∩ range (bases r)))
    (n : ℕ) (hn : 0 < n) (q r : κ × OrderedGridCellLabel d n hn) :
    convexHull ℝ (range (globallyRefinedBases bases n hn q)) ∩
        convexHull ℝ (range (globallyRefinedBases bases n hn r)) =
      convexHull ℝ (range (globallyRefinedBases bases n hn q) ∩
        range (globallyRefinedBases bases n hn r)) := by
  exact macroGridCellBasis_inter_of_ordered_macros
    (globallyOrderedBases bases q.1) (globallyOrderedBases bases r.1)
    (macroVertexRank bases) (globallyOrderedBases_strictMono bases q.1)
    (globallyOrderedBases_strictMono bases r.1) (globallyOrderedBases_inter bases hmacro q.1 r.1)
    n hn q.2.val.1 r.2.val.1 q.2.val.2 r.2.val.2 q.2.property r.2.property

/-- Construct the actual refined geometric complex from the proved physical
cell intersections. The displayed input concerns only the original macro mesh. -/
def globallyRefinedComplex
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (hmacro : ∀ q r, convexHull ℝ (range (bases q)) ∩ convexHull ℝ (range (bases r)) =
      convexHull ℝ (range (bases q) ∩ range (bases r)))
    (n : ℕ) (hn : 0 < n) : _root_.Geometry.SimplicialComplex ℝ E :=
  simplicialComplexFromBases (globallyRefinedBases bases n hn)
    (globallyRefinedBases_inter bases hmacro n hn)

theorem globallyRefinedComplex_mem_faces
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (hmacro : ∀ q r, convexHull ℝ (range (bases q)) ∩ convexHull ℝ (range (bases r)) =
      convexHull ℝ (range (bases q) ∩ range (bases r)))
    (n : ℕ) (hn : 0 < n) (s : Finset E) :
    s ∈ (globallyRefinedComplex bases hmacro n hn).faces ↔
      s.Nonempty ∧ ∃ q : κ, ∃ r : OrderedGridCellLabel d n hn,
        (s : Set E) ⊆ range (macroGridBases (globallyOrderedBases bases q) n hn r) := by
  rw [globallyRefinedComplex, simplicialComplexFromBases_mem_faces]
  simp only [globallyRefinedBases, Prod.exists]

theorem iUnion_macroGridBases_hulls
    (b : AffineBasis (Fin (d + 1)) ℝ E) (n : ℕ) (hn : 0 < n) :
    (⋃ r : OrderedGridCellLabel d n hn, convexHull ℝ (range (macroGridBases b n hn r))) =
      convexHull ℝ (range b) := by
  calc
    _ = (macroGridComplex b n hn).space :=
      (simplicialComplexFromBases_space (macroGridBases b n hn) (macroGridBases_inter b n hn)).symm
    _ = _ := macroGridComplex_space b n hn

/-- The refinement covers exactly the original closed macro space, at every
positive integer resolution, including all interfaces and boundaries. -/
theorem globallyRefinedComplex_space
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (hmacro : ∀ q r, convexHull ℝ (range (bases q)) ∩ convexHull ℝ (range (bases r)) =
      convexHull ℝ (range (bases q) ∩ range (bases r)))
    (n : ℕ) (hn : 0 < n) :
    (globallyRefinedComplex bases hmacro n hn).space =
      ⋃ q : κ, convexHull ℝ (range (bases q)) := by
  rw [globallyRefinedComplex, simplicialComplexFromBases_space]
  calc
    _ = ⋃ q : κ, ⋃ r : OrderedGridCellLabel d n hn,
        convexHull ℝ (range (macroGridBases (globallyOrderedBases bases q) n hn r)) := by
      ext x
      simp only [globallyRefinedBases, Set.mem_iUnion, Prod.exists]
    _ = ⋃ q : κ, convexHull ℝ (range (globallyOrderedBases bases q)) := by
      congr 1
      funext q
      exact iUnion_macroGridBases_hulls _ n hn
    _ = _ := by simp only [globallyOrderedBases_range]

theorem globallyRefinedComplex_space_eq_initial
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (hmacro : ∀ q r, convexHull ℝ (range (bases q)) ∩ convexHull ℝ (range (bases r)) =
      convexHull ℝ (range (bases q) ∩ range (bases r)))
    (n : ℕ) (hn : 0 < n) :
    (globallyRefinedComplex bases hmacro n hn).space =
      (simplicialComplexFromBases bases hmacro).space := by
  rw [globallyRefinedComplex_space, simplicialComplexFromBases_space]

theorem globallyRefinedComplex_finite_faces
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (hmacro : ∀ q r, convexHull ℝ (range (bases q)) ∩ convexHull ℝ (range (bases r)) =
      convexHull ℝ (range (bases q) ∩ range (bases r)))
    (n : ℕ) (hn : 0 < n) :
    (globallyRefinedComplex bases hmacro n hn).faces.Finite := by
  classical
  letI : Fintype (OrderedGridCellLabel d n hn) := by
    unfold OrderedGridCellLabel
    exact Fintype.ofFinite _
  exact simplicialComplexFromBases_finite_faces (globallyRefinedBases bases n hn)
    (globallyRefinedBases_inter bases hmacro n hn)

theorem globallyRefinedComplex_cell_mem_faces
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (hmacro : ∀ q r, convexHull ℝ (range (bases q)) ∩ convexHull ℝ (range (bases r)) =
      convexHull ℝ (range (bases q) ∩ range (bases r)))
    (n : ℕ) (hn : 0 < n) (q : κ × OrderedGridCellLabel d n hn) :
    basisCellVertices (globallyRefinedBases bases n hn q) ∈
      (globallyRefinedComplex bases hmacro n hn).faces := by
  apply (globallyRefinedComplex_mem_faces bases hmacro n hn _).mpr
  refine ⟨basisCellVertices_nonempty _, q.1, q.2, ?_⟩
  rw [coe_basisCellVertices]
  exact Set.Subset.rfl

theorem globallyRefinedBases_vertices_subset_macro
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (q : κ × OrderedGridCellLabel d n hn) :
    range (globallyRefinedBases bases n hn q) ⊆ convexHull ℝ (range (bases q.1)) := by
  have h := macroGridCellBasis_vertices_subset_macro (globallyOrderedBases bases q.1)
    n hn q.2.val.1 q.2.val.2 q.2.property
  simpa only [globallyRefinedBases, macroGridBases, globallyOrderedBases_range] using h

theorem globallyRefinedComplex_face_subset_macro
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (hmacro : ∀ q r, convexHull ℝ (range (bases q)) ∩ convexHull ℝ (range (bases r)) =
      convexHull ℝ (range (bases q) ∩ range (bases r)))
    (n : ℕ) (hn : 0 < n) (s : Finset E)
    (hs : s ∈ (globallyRefinedComplex bases hmacro n hn).faces) :
    ∃ q : κ, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (range (bases q)) := by
  obtain ⟨_, q, r, hsub⟩ := (globallyRefinedComplex_mem_faces bases hmacro n hn s).mp hs
  refine ⟨q, (convexHull_mono hsub).trans ?_⟩
  exact convexHull_min (globallyRefinedBases_vertices_subset_macro bases n hn (q, r))
    (convex_convexHull ℝ _)

/-- All actual global full cells have one positive diameter/inradius bound
before every resolution. The supplied norm is used throughout. -/
theorem exists_globallyRefinedBases_shape_bounds [Nontrivial E]
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) :
    ∃ a₀ b₀ κ₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧ 0 < κ₀ ∧
      ∀ (n : ℕ) (hn : 0 < n) (q : κ × OrderedGridCellLabel d n hn),
        let P := convexHull ℝ (range (globallyRefinedBases bases n hn q))
        P.Nonempty ∧ Bornology.IsBounded P ∧ a₀ * (n : ℝ)⁻¹ ≤ Metric.diam P ∧
          Metric.diam P ≤ b₀ * (n : ℝ)⁻¹ ∧ 0 < physicalInradius P ∧
          Metric.diam P / physicalInradius P ≤ κ₀ := by
  obtain ⟨a₀, b₀, κ₀, ha₀, hb₀, hκ₀, hshape⟩ :=
    exists_macroGridCell_shape_bounds (globallyOrderedBases bases)
  refine ⟨a₀, b₀, κ₀, ha₀, hb₀, hκ₀, ?_⟩
  intro n hn q
  simpa only [globallyRefinedBases, macroGridBases] using
    hshape q.1 n hn q.2.val.1 q.2.val.2

/-- Each original macro supplies a constructed scalar-similar marked cell in
the actual global complex. Its anchor is the globally first macro vertex. -/
theorem globallyRefinedComplex_marked_cell_mem_faces
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E)
    (hmacro : ∀ q r, convexHull ℝ (range (bases q)) ∩ convexHull ℝ (range (bases r)) =
      convexHull ℝ (range (bases q) ∩ range (bases r)))
    (n : ℕ) (hn : 0 < n) (q : κ) :
    basisCellVertices (markedMacroCellBasis (globallyOrderedBases bases q) n hn) ∈
      (globallyRefinedComplex bases hmacro n hn).faces := by
  let r : OrderedGridCellLabel d n hn :=
    ⟨(zeroGridBase n hn, Equiv.refl (Fin d)), orderedCellAdmissible_zeroGridBase n hn⟩
  have h := globallyRefinedComplex_cell_mem_faces bases hmacro n hn (q, r)
  simpa only [globallyRefinedBases, macroGridBases, r, markedMacroCellBasis] using h

theorem globallyMarkedCell_carrier
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) (n : ℕ) (hn : 0 < n) (q : κ) :
    convexHull ℝ (range (markedMacroCellBasis (globallyOrderedBases bases q) n hn)) =
      AffineMap.homothety (globallyOrderedBases bases q 0) (n : ℝ)⁻¹ ''
        convexHull ℝ (range (bases q)) := by
  simpa only [globallyOrderedBases_range] using
    markedMacroCellBasis_carrier (globallyOrderedBases bases q) n hn

end
end RitzMain.Geometry.OrderedRefinement
