import RitzMain.Realization.GridAffineCutComplex
import RitzMain.Geometry.PolytopalTriangulationInduction

/-! Exact closure and frontier of a strict nodal affine sublevel set. -/

set_option autoImplicit false
open Set
open scoped Classical
noncomputable section

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar

variable {d : ℕ}
local notation "Complex" => _root_.Geometry.SimplicialComplex ℝ (E d)

theorem exists_negative_vertex_of_affine_nonpositive_hull
    (V : Finset (E d)) (a : E d →ᵃ[ℝ] ℝ) (hnz : ∀ z ∈ V, a z ≠ 0)
    {x : E d} (hx : x ∈ convexHull ℝ (V : Set (E d))) (hax : a x ≤ 0) :
    ∃ z ∈ V, a z < 0 := by
  by_contra h
  push Not at h
  have hsub : a '' (V : Set (E d)) ⊆ Ioi 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact lt_of_le_of_ne (h z hz) (hnz z hz).symm
  have hx' : a x ∈ convexHull ℝ (a '' (V : Set (E d))) := by
    rw [← a.image_convexHull]
    exact ⟨x, hx, rfl⟩
  exact (not_lt_of_ge hax) (convexHull_min hsub (convex_Ioi _) hx')

theorem mem_closure_convex_affine_negative (a : E d →ᵃ[ℝ] ℝ)
    {S : Set (E d)} (hS : Convex ℝ S) {x z : E d} (hx : x ∈ S) (hz : z ∈ S)
    (ha : a x ≤ 0) (hza : a z < 0) : x ∈ closure (S ∩ {y | a y < 0}) := by
  let γ : ℝ →ᵃ[ℝ] E d := AffineMap.lineMap x z
  have hγ : Continuous γ := γ.continuous_of_finiteDimensional
  have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have hsub : γ '' Ioc (0 : ℝ) 1 ⊆ S ∩ {y | a y < 0} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hS.lineMap_mem hx hz ⟨ht.1.le, ht.2⟩, ?_⟩
    change a (AffineMap.lineMap x z t) < 0
    rw [a.apply_lineMap, AffineMap.lineMap_apply_ring]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) ha)
      (mul_neg_of_pos_of_neg ht.1 hza)
  have h := image_closure_subset_closure_image hγ (s := Ioc (0 : ℝ) 1) ⟨0, h0, rfl⟩
  have hzero : γ 0 = x := AffineMap.lineMap_apply_zero x z
  rw [hzero] at h
  exact closure_mono hsub h

theorem physicalCellNodalAffine_ne_zero_at_vertex (R : Complex) (v : E d → ℝ)
    (hnz : ∀ z ∈ R.vertices, v z ≠ 0) (s : simplicialTopCells R) {z : E d} (hz : z ∈ s.val) :
    physicalCellNodalAffine R v s z ≠ 0 := by
  rw [physicalCellNodalAffine_at_vertex R v s hz]
  apply hnz
  exact R.mem_vertices.mpr (R.down_closed s.property.1
    (Finset.singleton_subset_iff.mpr hz) (Finset.singleton_nonempty _))

/-- No zero original vertex creates a spurious zero-only cut component. -/
theorem gridAffineCutCell_subset_closure_negative (R : Complex) (v : E d → ℝ)
    (hnz : ∀ z ∈ R.vertices, v z ≠ 0) (s : simplicialTopCells R) :
    gridAffineCutCell R v s ⊆ closure (gridNegativeSet R v) := by
  rintro x ⟨hx, ha⟩
  let a := physicalCellNodalAffine R v s
  obtain ⟨z, hz, haz⟩ := exists_negative_vertex_of_affine_nonpositive_hull s.val a
    (fun _ hz => physicalCellNodalAffine_ne_zero_at_vertex R v hnz s hz) hx ha
  have hz' : z ∈ simplicialTopCellHull R s := subset_convexHull ℝ _ hz
  have h := mem_closure_convex_affine_negative a (convex_convexHull ℝ _) hx hz' ha haz
  apply closure_mono _ h
  rintro y ⟨hy, hva⟩
  refine ⟨R.convexHull_subset_space s.property.1 hy, ?_⟩
  change physicalNodalInterpolant R v y < 0
  rwa [physicalNodalInterpolant_on_cell R v s hy]

theorem closure_gridNegativeSet_eq_cut_union (R : Complex) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (v : E d → ℝ) (hnz : ∀ z ∈ R.vertices, v z ≠ 0) :
    closure (gridNegativeSet R v) = ⋃₀ gridAffineCutFaceFamily R v := by
  rw [gridAffineCutFaceFamily, sUnion_polytopalFaceClosure]
  refine Subset.antisymm (closure_minimal ?_ (sUnion_gridAffineCutFamily_isClosed R hR v)) ?_
  · rw [sUnion_gridAffineCutFamily_eq_sublevel R hR b hspace v]
    intro x hx
    exact ⟨hx.1, (show physicalNodalInterpolant R v x < 0 from hx.2).le⟩
  · rintro x ⟨P, ⟨s, rfl⟩, hx⟩
    exact gridAffineCutCell_subset_closure_negative R v hnz s hx

theorem closure_gridNegativeSet_eq_sublevel (R : Complex) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (v : E d → ℝ) (hnz : ∀ z ∈ R.vertices, v z ≠ 0) :
    closure (gridNegativeSet R v) = R.space ∩ {x | physicalNodalInterpolant R v x ≤ 0} := by
  rw [closure_gridNegativeSet_eq_cut_union R hR b hspace v hnz, gridAffineCutFaceFamily,
    sUnion_polytopalFaceClosure, sUnion_gridAffineCutFamily_eq_sublevel R hR b hspace]

theorem frontier_gridNegativeSet_eq_zero (R : Complex) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (v : E d → ℝ) (hnz : ∀ z ∈ R.vertices, v z ≠ 0)
    (hInside : gridNegativeSet R v ⊆ interior R.space) :
    frontier (gridNegativeSet R v) = R.space ∩ {x | physicalNodalInterpolant R v x = 0} := by
  rw [(gridNegativeSet_isOpen R hR b hspace v hInside).frontier_eq,
    closure_gridNegativeSet_eq_sublevel R hR b hspace v hnz]
  ext x
  simp only [gridNegativeSet, mem_sdiff, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨⟨hx, hle⟩, hnot⟩
    exact ⟨hx, le_antisymm hle (le_of_not_gt (fun hlt => hnot ⟨hx, hlt⟩))⟩
  · rintro ⟨hx, he⟩
    exact ⟨⟨hx, he.le⟩, fun hh => (ne_of_lt hh.2) he⟩

/-- The strict negative set is the interior of its exact cut carrier. A
zero point in an original cell is approached through positive points in
that same cell, using a strictly positive original vertex. -/
theorem interior_closure_gridNegativeSet (R : Complex) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (v : E d → ℝ) (hnz : ∀ z ∈ R.vertices, v z ≠ 0)
    (hInside : gridNegativeSet R v ⊆ interior R.space) :
    interior (closure (gridNegativeSet R v)) = gridNegativeSet R v := by
  have hOpen := gridNegativeSet_isOpen R hR b hspace v hInside
  have hclose := closure_gridNegativeSet_eq_sublevel R hR b hspace v hnz
  refine Subset.antisymm ?_ (interior_maximal subset_closure hOpen)
  intro x hx
  have hsub := interior_subset hx
  rw [hclose] at hsub
  refine ⟨hsub.1, ?_⟩
  change physicalNodalInterpolant R v x < 0
  apply lt_of_le_of_ne (show physicalNodalInterpolant R v x ≤ 0 from hsub.2)
  intro hzero
  have hcover : (⋃ s : simplicialTopCells R, simplicialTopCellHull R s) = R.space :=
    (physical_topCellUnion_eq_simplexHull R hR b hspace).trans hspace.symm
  obtain ⟨s, hs⟩ := mem_iUnion.mp (hcover.symm ▸ hsub.1)
  let a := physicalCellNodalAffine R v s
  have hax : a x = 0 := (physicalNodalInterpolant_on_cell R v s hs).symm.trans hzero
  have hnx : (-a) x ≤ 0 := by simp [hax]
  have hnnz (z : E d) (hz : z ∈ s.val) : (-a) z ≠ 0 := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_ne_zero] using
      physicalCellNodalAffine_ne_zero_at_vertex R v hnz s hz
  obtain ⟨z, hz, hza⟩ := exists_negative_vertex_of_affine_nonpositive_hull s.val (-a) hnnz hs hnx
  have h := mem_closure_convex_affine_negative (-a) (convex_convexHull ℝ _) hs
    (subset_convexHull ℝ _ hz) hnx hza
  have hh : simplicialTopCellHull R s ∩ {y | (-a) y < 0} ⊆ (closure (gridNegativeSet R v))ᶜ := by
    rintro y ⟨hy, hp⟩ hy'
    rw [hclose] at hy'
    have hval : physicalNodalInterpolant R v y ≤ 0 := hy'.2
    rw [physicalNodalInterpolant_on_cell R v s hy] at hval
    have hle : a y ≤ 0 := hval
    change (-a) y < 0 at hp
    simp only [AffineMap.coe_neg, Pi.neg_apply] at hp
    linarith
  have hxcompl := closure_mono hh h
  rw [closure_compl] at hxcompl
  exact hxcompl hx

/-- The zero slice of one actual clipped cell is itself an exposed face. -/
def gridAffineCutZeroFace (R : Complex) (v : E d → ℝ) (s : simplicialTopCells R) : Set (E d) :=
  gridAffineCutCell R v s ∩ {x | physicalNodalInterpolant R v x = 0}

theorem gridAffineCutZeroFace_isExposed (R : Complex) (v : E d → ℝ) (s : simplicialTopCells R) :
    IsExposed ℝ (gridAffineCutCell R v s) (gridAffineCutZeroFace R v s) := by
  let a := physicalCellNodalAffine R v s
  let l := a.linear.toContinuousLinearMap
  have he (x : E d) : a x = l x + a 0 := affine_apply_eq_linear_continuous_add_origin a x
  have hle (x : E d) (hx : x ∈ gridAffineCutCell R v s) : l x ≤ -a 0 := by
    have hh : a x ≤ 0 := hx.2
    rw [he x] at hh
    linarith
  have hs : gridAffineCutZeroFace R v s = {x ∈ gridAffineCutCell R v s | l x = -a 0} := by
    ext x
    constructor
    · rintro ⟨hx, hz⟩
      refine ⟨hx, ?_⟩
      have hax : a x = 0 := (physicalNodalInterpolant_on_cell R v s hx.1).symm.trans hz
      rw [he x] at hax
      linarith
    · rintro ⟨hx, hz⟩
      refine ⟨hx, ?_⟩
      change physicalNodalInterpolant R v x = 0
      rw [physicalNodalInterpolant_on_cell R v s hx.1]
      change a x = 0
      rw [he x]
      linarith
  rw [hs]
  exact isExposed_level_of_le _ l _ hle

/-- Pointwise frontier coverage from literal zero faces of the original cut
cells. Any coherent cell triangulation with the stated carrier restrictions
therefore gives the actual boundary hull covering property. -/
theorem gridCut_boundaryHull_cover (R : Complex) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (v : E d → ℝ) (hnz : ∀ z ∈ R.vertices, v z ≠ 0)
    (hInside : gridNegativeSet R v ⊆ interior R.space)
    (L : Complex) (hL : ∀ P ∈ gridAffineCutFaceFamily R v, (restrictComplex L P).space = P) :
    ∀ x ∈ frontier (gridNegativeSet R v), ∃ s ∈ L.faces,
      x ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ frontier (gridNegativeSet R v) := by
  intro x hx
  have hFront := frontier_gridNegativeSet_eq_zero R hR b hspace v hnz hInside
  rw [hFront] at hx
  have hcover : (⋃ s : simplicialTopCells R, simplicialTopCellHull R s) = R.space :=
    (physical_topCellUnion_eq_simplexHull R hR b hspace).trans hspace.symm
  obtain ⟨t, ht⟩ := mem_iUnion.mp (hcover.symm ▸ hx.1)
  let Z := gridAffineCutZeroFace R v t
  have hxZ : x ∈ Z := by
    refine ⟨?_, hx.2⟩
    rw [gridAffineCutCell_eq_common_sublevel]
    exact ⟨ht, hx.2.le⟩
  have hZ : Z ∈ gridAffineCutFaceFamily R v :=
    ⟨⟨x, hxZ⟩, gridAffineCutCell R v t, mem_range_self t, gridAffineCutZeroFace_isExposed R v t⟩
  have hxL : x ∈ (restrictComplex L Z).space := by
    rw [hL Z hZ]
    exact hxZ
  obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxL
  refine ⟨s, hs.1, hxs, ?_⟩
  intro y hy
  have hyZ : y ∈ Z := by
    rw [← hL Z hZ]
    exact (restrictComplex L Z).convexHull_subset_space hs hy
  rw [hFront]
  exact ⟨R.convexHull_subset_space t.property.1 hyZ.1.1, hyZ.2⟩

/-- Fully actual finite conforming triangulation of the negative set. The
separate centroid construction strengthens the choice of the local cells. -/
theorem exists_gridAffineCut_triangulation (R : Complex) (hR : R.faces.Finite)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (hspace : R.space = affineBasisHull b)
    (v : E d → ℝ) (hnz : ∀ z ∈ R.vertices, v z ≠ 0)
    (hInside : gridNegativeSet R v ⊆ interior R.space) :
    ∃ L : Complex, L.space = closure (gridNegativeSet R v) ∧ L.faces.Finite ∧
      (∀ s ∈ L.faces, interior (convexHull ℝ (s : Set (E d))) ⊆ gridNegativeSet R v) ∧
      (∀ x ∈ frontier (gridNegativeSet R v), ∃ s ∈ L.faces,
        x ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ frontier (gridNegativeSet R v)) := by
  let C := gridAffineCutFaceFamily R v
  obtain ⟨hCf, hCne, hCpoly, hCmeet, hCfaces⟩ := gridAffineCutFaceFamily_structure R hR v
  obtain ⟨L, hLspace, hLf, _, hLcover, _⟩ :=
    exists_prescribed_polytopal_triangulation C ∅ (empty_subset _) hCne hCpoly hCmeet hCfaces
      (fun _ hp => False.elim hp) (⊥ : Complex)
      (by simp only [_root_.Geometry.SimplicialComplex.space_bot, sUnion_empty])
      (by rw [_root_.Geometry.SimplicialComplex.faces_bot]; exact finite_empty)
      (by
        intro s hs
        rw [_root_.Geometry.SimplicialComplex.faces_bot] at hs
        exact False.elim hs) hCf
  have hspaceL := hLspace.trans (closure_gridNegativeSet_eq_cut_union R hR b hspace v hnz).symm
  refine ⟨L, hspaceL, hLf, ?_, gridCut_boundaryHull_cover R hR b hspace v hnz hInside L hLcover⟩
  intro s hs
  rw [← interior_closure_gridNegativeSet R hR b hspace v hnz hInside, ← hspaceL]
  exact interior_mono (L.convexHull_subset_space hs)

end RitzMain.Geometry.SmoothCut
