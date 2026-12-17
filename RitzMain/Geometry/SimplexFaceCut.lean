import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.Tactic

/-!
Actual cuts of a simplex cell by a vertex face of a containing simplex.

A macro face is the convex hull of a specified subset of the genuine macro
affine basis. Its omitted barycentric coordinates vanish. Nonnegative cell
weights and nonnegative macro coordinates force every positive-weight cell
vertex onto that face. Thus the intersection is precisely the hull of the
cell vertices on the macro face. Empty and whole vertex subsets are included.
-/

set_option autoImplicit false
open Set Finset
open scoped BigOperators

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [AddCommGroup E] [Module ℝ E]

theorem coord_eq_zero_on_vertex_face (b : AffineBasis ι ℝ E) (I : Set ι)
    {x : E} (hx : x ∈ convexHull ℝ (b '' I)) {i : ι} (hi : i ∉ I) :
    b.coord i x = 0 := by
  have hzero : EqOn (b.coord i) (AffineMap.const ℝ E 0) (b '' I) := by
    rintro _ ⟨j, hj, rfl⟩
    change b.coord i (b j) = 0
    apply b.coord_apply_ne
    intro heq
    subst j
    exact hi hj
  exact ((AffineMap.eqOn_affineSpan hzero).mono (convexHull_subset_affineSpan _)) hx

/-- A genuine macro vertex face is characterized by nonnegative coordinates
and zero coordinates at all omitted indices. -/
theorem mem_vertex_face_iff (b : AffineBasis ι ℝ E) (I : Set ι) (x : E) :
    x ∈ convexHull ℝ (b '' I) ↔
      x ∈ convexHull ℝ (range b) ∧ ∀ i ∉ I, b.coord i x = 0 := by
  constructor
  · intro hx
    refine ⟨convexHull_mono (by rintro _ ⟨i, _, rfl⟩; exact mem_range_self i) hx,
      fun i hi => coord_eq_zero_on_vertex_face b I hx hi⟩
  · rintro ⟨hx, hzero⟩
    have hw : ∀ i, 0 ≤ b.coord i x := by
      simpa only [b.convexHull_eq_nonneg_coord, Set.mem_setOf_eq] using hx
    have hmem := (convex_convexHull ℝ (b '' I)).finsum_mem
      (w := fun i => b.coord i x) (z := b) hw
      (by simpa only [finsum_eq_sum_of_fintype] using b.sum_coord_apply_eq_one x)
      (fun i hne => subset_convexHull ℝ _ ⟨i, by
        by_contra hi
        exact hne (hzero i hi), rfl⟩)
    simpa only [finsum_eq_sum_of_fintype, b.linear_combination_coord_eq_self] using hmem

/-- Any actual affine scalar map commutes with the basis reconstruction. -/
theorem affine_apply_coord_sum (p : AffineBasis κ ℝ E) (f : E →ᵃ[ℝ] ℝ) (x : E) :
    f x = ∑ k, p.coord k x * f (p k) := by
  conv_lhs => rw [← p.affineCombination_coord_eq_self x]
  rw [Finset.univ.map_affineCombination _ _ (p.sum_coord_apply_eq_one x) f,
    Finset.univ.affineCombination_eq_linear_combination _ _ (p.sum_coord_apply_eq_one x)]
  simp only [Function.comp_apply, smul_eq_mul]

theorem coord_zero_of_pos_weight_on_vertex_face
    (b : AffineBasis ι ℝ E) (p : AffineBasis κ ℝ E) (I : Set ι)
    (hp : range p ⊆ convexHull ℝ (range b)) {x : E}
    (hxp : x ∈ convexHull ℝ (range p)) (hxf : x ∈ convexHull ℝ (b '' I))
    {k : κ} (hk : 0 < p.coord k x) {i : ι} (hi : i ∉ I) :
    b.coord i (p k) = 0 := by
  have hw : ∀ l, 0 ≤ p.coord l x := by
    simpa only [p.convexHull_eq_nonneg_coord, Set.mem_setOf_eq] using hxp
  have hc : ∀ l, 0 ≤ b.coord i (p l) := by
    intro l
    have h := hp (mem_range_self l)
    rw [b.convexHull_eq_nonneg_coord] at h
    exact h i
  have hle : p.coord k x * b.coord i (p k) ≤ b.coord i x := by
    calc
      _ ≤ ∑ l, p.coord l x * b.coord i (p l) :=
        Finset.single_le_sum (fun l _ => mul_nonneg (hw l) (hc l)) (mem_univ k)
      _ = b.coord i x := (affine_apply_coord_sum p (b.coord i) x).symm
  rw [coord_eq_zero_on_vertex_face b I hxf hi] at hle
  have hmul : p.coord k x * b.coord i (p k) = 0 :=
    le_antisymm hle (mul_nonneg hk.le (hc k))
  exact (mul_eq_zero.mp hmul).resolve_left hk.ne'

theorem vertex_mem_face_of_coord_pos
    (b : AffineBasis ι ℝ E) (p : AffineBasis κ ℝ E) (I : Set ι)
    (hp : range p ⊆ convexHull ℝ (range b)) {x : E}
    (hxp : x ∈ convexHull ℝ (range p)) (hxf : x ∈ convexHull ℝ (b '' I))
    {k : κ} (hk : 0 < p.coord k x) : p k ∈ convexHull ℝ (b '' I) := by
  apply (mem_vertex_face_iff b I (p k)).mpr
  exact ⟨hp (mem_range_self k), fun i hi =>
    coord_zero_of_pos_weight_on_vertex_face b p I hp hxp hxf hk hi⟩

/-- A cell inside an actual macro simplex is never cut through its interior
by a macro vertex face: the cut is the hull of its vertices on that face. -/
theorem convexHull_cell_inter_vertex_face
    (b : AffineBasis ι ℝ E) (p : AffineBasis κ ℝ E) (I : Set ι)
    (hp : range p ⊆ convexHull ℝ (range b)) :
    convexHull ℝ (range p) ∩ convexHull ℝ (b '' I) =
      convexHull ℝ (range p ∩ convexHull ℝ (b '' I)) := by
  ext x
  constructor
  · rintro ⟨hxp, hxf⟩
    have hw : ∀ k, 0 ≤ p.coord k x := by
      simpa only [p.convexHull_eq_nonneg_coord, Set.mem_setOf_eq] using hxp
    have hmem := (convex_convexHull ℝ
      (range p ∩ convexHull ℝ (b '' I))).finsum_mem
      (w := fun k => p.coord k x) (z := p) hw
      (by simpa only [finsum_eq_sum_of_fintype] using p.sum_coord_apply_eq_one x)
      (fun k hne => subset_convexHull ℝ _ ⟨mem_range_self k,
        vertex_mem_face_of_coord_pos b p I hp hxp hxf ((hw k).lt_of_ne' hne)⟩)
    simpa only [finsum_eq_sum_of_fintype, p.linear_combination_coord_eq_self] using hmem
  · intro hx
    exact ⟨convexHull_mono Set.inter_subset_left hx,
      convexHull_min Set.inter_subset_right (convex_convexHull ℝ _) hx⟩

end
end RitzMain.Geometry.OrderedRefinement
