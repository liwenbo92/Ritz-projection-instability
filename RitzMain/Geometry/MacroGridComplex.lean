import RitzMain.Geometry.MacroReferenceMap

/-!
Actual physical grid bases and their within-macro simplicial complex.

The physical cells are affine images of the constructed reference grid cells.
Their common-face intersection theorem is transported by the proved injective
macro chart, and the generated faces are exactly the finite images of reference
faces. No compatibility between different macro simplices is assumed here.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

section AlgebraicTransport

variable {ι V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Transport a full affine basis through an actual affine equivalence. -/
def affineEquivImageBasis (p : AffineBasis ι ℝ V) (e : V ≃ᵃ[ℝ] W) :
    AffineBasis ι ℝ W where
  toFun := e ∘ p
  ind' := p.ind.map' e.toAffineMap e.injective
  tot' := by
    rw [Set.range_comp]
    exact e.toAffineMap.span_eq_top_of_surjective e.surjective p.tot

@[simp] theorem affineEquivImageBasis_apply (p : AffineBasis ι ℝ V)
    (e : V ≃ᵃ[ℝ] W) (i : ι) : affineEquivImageBasis p e i = e (p i) := rfl

theorem affineEquivImageBasis_range (p : AffineBasis ι ℝ V) (e : V ≃ᵃ[ℝ] W) :
    range (affineEquivImageBasis p e) = e '' range p := by
  change range (e ∘ p) = e '' range p
  exact Set.range_comp _ _

/-- Injective affine transport preserves an actual common-vertex hull
intersection identity. -/
theorem affineMap_image_convexHull_inter (f : V →ᵃ[ℝ] W)
    (hf : Function.Injective f) (s t : Set V)
    (hcell : convexHull ℝ s ∩ convexHull ℝ t = convexHull ℝ (s ∩ t)) :
    convexHull ℝ (f '' s) ∩ convexHull ℝ (f '' t) =
      convexHull ℝ ((f '' s) ∩ (f '' t)) := by
  calc
    _ = f '' (convexHull ℝ s ∩ convexHull ℝ t) := by
      rw [Set.image_inter hf, f.image_convexHull, f.image_convexHull]
    _ = f '' convexHull ℝ (s ∩ t) := congrArg (fun u => f '' u) hcell
    _ = convexHull ℝ (f '' (s ∩ t)) := f.image_convexHull _
    _ = _ := by rw [Set.image_inter hf]

end AlgebraicTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- The actual physical grid-cell affine basis inside one macro chart. -/
def macroGridCellBasis (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    AffineBasis (Fin (d + 1)) ℝ E :=
  affineEquivImageBasis (gridCellBasis n hn v σ) (macroReferenceEquiv b)

@[simp] theorem macroGridCellBasis_apply (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
    (i : Fin (d + 1)) :
    macroGridCellBasis b n hn v σ i = macroReferenceMap b (gridCellBasis n hn v σ i) := rfl

theorem macroGridCellBasis_range (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    range (macroGridCellBasis b n hn v σ) =
      macroReferenceMap b '' range (gridCellBasis n hn v σ) := by
  exact affineEquivImageBasis_range _ _

theorem macroGridCellBasis_carrier (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    convexHull ℝ (range (macroGridCellBasis b n hn v σ)) =
      macroReferenceMap b '' convexHull ℝ (range (gridCellBasis n hn v σ)) := by
  rw [macroGridCellBasis_range, (macroReferenceMap b).image_convexHull]

theorem macroGridCellBasis_vertices_subset_macro (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
    (hadm : orderedCellAdmissible n hn v σ) :
    range (macroGridCellBasis b n hn v σ) ⊆ convexHull ℝ (range b) := by
  rintro x ⟨i, rfl⟩
  rw [macroGridCellBasis_apply, ← macroReferenceMap_image_orderedUnitSimplex b]
  exact ⟨gridCellBasis n hn v σ i, hadm i, rfl⟩

theorem macroGridCellBasis_carrier_subset_macro (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
    (hadm : orderedCellAdmissible n hn v σ) :
    convexHull ℝ (range (macroGridCellBasis b n hn v σ)) ⊆ convexHull ℝ (range b) := by
  exact convexHull_min (macroGridCellBasis_vertices_subset_macro b n hn v σ hadm)
    (convex_convexHull ℝ _)

/-- No new cell-intersection premise is introduced by the physical chart. -/
theorem macroGridCellBasis_inter (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (v w : Fin d → Fin n) (σ τ : Equiv.Perm (Fin d)) :
    convexHull ℝ (range (macroGridCellBasis b n hn v σ)) ∩
        convexHull ℝ (range (macroGridCellBasis b n hn w τ)) =
      convexHull ℝ (range (macroGridCellBasis b n hn v σ) ∩
        range (macroGridCellBasis b n hn w τ)) := by
  simpa only [macroGridCellBasis_range] using
    affineMap_image_convexHull_inter (macroReferenceMap b) (macroReferenceMap_injective b)
      (range (gridCellBasis n hn v σ)) (range (gridCellBasis n hn w τ))
      (convexHull_gridCellBasis_inter n hn v w σ τ)

def macroGridBases (b : AffineBasis (Fin (d + 1)) ℝ E) (n : ℕ) (hn : 0 < n) :
    OrderedGridCellLabel d n hn → AffineBasis (Fin (d + 1)) ℝ E :=
  fun q => macroGridCellBasis b n hn q.val.1 q.val.2

theorem macroGridBases_inter (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (q r : OrderedGridCellLabel d n hn) :
    convexHull ℝ (range (macroGridBases b n hn q)) ∩
        convexHull ℝ (range (macroGridBases b n hn r)) =
      convexHull ℝ (range (macroGridBases b n hn q) ∩ range (macroGridBases b n hn r)) :=
  macroGridCellBasis_inter b n hn q.val.1 r.val.1 q.val.2 r.val.2

/-- The actual geometric simplicial complex of physical cells in one macro. -/
def macroGridComplex (b : AffineBasis (Fin (d + 1)) ℝ E) (n : ℕ) (hn : 0 < n) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  simplicialComplexFromBases (macroGridBases b n hn) (macroGridBases_inter b n hn)

open scoped Classical in
/-- Physical faces are precisely the finite images of actual reference faces. -/
theorem macroGridComplex_mem_faces (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (t : Finset E) :
    t ∈ (macroGridComplex b n hn).faces ↔
      ∃ s : Finset (Fin d → ℝ), s ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = s.image (macroReferenceMap b) := by
  classical
  rw [macroGridComplex, simplicialComplexFromBases_mem_faces]
  constructor
  · rintro ⟨ht, q, hq⟩
    let s := t.image (macroReferenceInverse b)
    refine ⟨s, ?_, ?_⟩
    · apply (orderedGridReferenceComplex_mem_faces n hn _).mpr
      refine ⟨ht.image _, q.val.1, q.val.2, q.property, ?_⟩
      intro x hx
      obtain ⟨z, hzt, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, hi⟩ := hq hzt
      refine ⟨i, ?_⟩
      rw [← hi]
      change gridCellBasis n hn q.val.1 q.val.2 i =
        macroReferenceInverse b (macroReferenceMap b (gridCellBasis n hn q.val.1 q.val.2 i))
      exact (macroReferenceInverse_map b _).symm
    · exact (finset_image_image_eq_of_inverse_on t (macroReferenceInverse b)
        (macroReferenceMap b) (fun x _ => macroReferenceMap_inverse b x)).symm
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hsne, v, σ, hadm, hsub⟩ := (orderedGridReferenceComplex_mem_faces n hn s).mp hs
    refine ⟨hsne.image _, ⟨(v, σ), hadm⟩, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, rfl⟩ := hsub hy
    exact ⟨i, macroGridCellBasis_apply b n hn v σ i⟩

/-- The physical grid fills the actual macro simplex, including its boundary. -/
theorem macroGridComplex_space (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) :
    (macroGridComplex b n hn).space = convexHull ℝ (range b) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨s, hs, rfl⟩ := (macroGridComplex_mem_faces b n hn t).mp ht
    rw [Finset.coe_image, ← (macroReferenceMap b).image_convexHull] at hxt
    obtain ⟨y, hy, rfl⟩ := hxt
    have hys : y ∈ (orderedGridReferenceComplex (d := d) n hn).space :=
      _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hy⟩
    rw [orderedGridReferenceComplex_space] at hys
    rw [← macroReferenceMap_image_orderedUnitSimplex b]
    exact ⟨y, hys, rfl⟩
  · intro hx
    rw [← macroReferenceMap_image_orderedUnitSimplex b] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← orderedGridReferenceComplex_space n hn] at hy
    obtain ⟨s, hs, hys⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hy
    apply _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
    refine ⟨s.image (macroReferenceMap b), (macroGridComplex_mem_faces b n hn _).mpr
      ⟨s, hs, rfl⟩, ?_⟩
    rw [Finset.coe_image, ← (macroReferenceMap b).image_convexHull]
    exact ⟨y, hys, rfl⟩

theorem macroGridComplex_finite_faces (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) : (macroGridComplex b n hn).faces.Finite := by
  classical
  letI : Fintype (OrderedGridCellLabel d n hn) := by
    unfold OrderedGridCellLabel
    exact Fintype.ofFinite _
  exact simplicialComplexFromBases_finite_faces (macroGridBases b n hn) (macroGridBases_inter b n hn)

theorem macroGridCellBasis_cell_mem_faces (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d))
    (hadm : orderedCellAdmissible n hn v σ) :
    basisCellVertices (macroGridCellBasis b n hn v σ) ∈ (macroGridComplex b n hn).faces := by
  rw [macroGridComplex, simplicialComplexFromBases_mem_faces]
  refine ⟨basisCellVertices_nonempty _, ⟨(v, σ), hadm⟩, ?_⟩
  rw [coe_basisCellVertices]
  exact Set.Subset.rfl

end
end RitzMain.Geometry.OrderedRefinement
