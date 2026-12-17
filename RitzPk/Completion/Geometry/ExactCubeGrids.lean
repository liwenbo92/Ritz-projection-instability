import RitzPk.Completion.Geometry.ExactCubeMetric
import RitzPk.Geometry.RegularBasisUnion
import RitzMain.Geometry.GridReferenceComplex

/-!
# An enclosing dyadic family with every full diameter attained

Use every permutation over each small closed box. All simplices contain
both ends of the same main diagonal. The side is exactly 2^(-m) even
when the enclosing cube is very large. The mesh conformity and physical
shape estimates use the original P1 grid, without changing its sources.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open Set Metric
open scoped Classical BigOperators

variable {d : ℕ}

namespace ExactCube

variable {L : ℝ} (w : E d) (hL : 0 < L) (n : ℕ) (hn : 0 < n)

/-- The lower corner is independent of the permutation. -/
def corner (v : Fin d → Fin n) : E d :=
  affineLinear (dilation d L hL) w (gridOrigin v)

def bases (q : GridCellLabel d n) : AffineBasis (Fin (d+1)) ℝ (E d) :=
  affineImageBasis (gridBases n hn q) (dilation d L hL) w

theorem common_face (q s : GridCellLabel d n) :
    basisHull (bases w hL n hn) q ∩ basisHull (bases w hL n hn) s =
      convexHull ℝ (range (bases w hL n hn q) ∩ range (bases w hL n hn s)) := by
  let T := dilation d L hL
  have he (i : GridCellLabel d n) :
      range (bases w hL n hn i) = affineLinear T w '' range (gridBases n hn i) :=
    (affineLinear_image_range T w (gridBases n hn i)).symm
  unfold basisHull
  rw [he,he]
  exact affineMap_image_convexHull_inter (affineLinear T w) (affineLinear_bijective T w).1
    _ _ (gridBases_inter n hn q s)

theorem covers : cube w L ⊆ basisUnion (bases w hL n hn) := by
  rw [← cube_image w hL (affineLinear (dilation d L hL) w) (affine_coordinate w hL)]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨v,σ,hcell⟩ := exists_gridCell_contains n hn x hx
  refine mem_iUnion.mpr ⟨(v,σ),?_⟩
  unfold basisHull bases
  rw [affineImageBasis_carrier]
  exact ⟨x,hcell,rfl⟩

def chart (v : Fin d → Fin n) : (Fin d → ℝ) → E d :=
  affineLinear (dilation d L hL) w ∘ homothetyAffine (gridOrigin v) (n:ℝ)⁻¹

theorem chart_coordinate (v : Fin d → Fin n) (t : Fin d → ℝ) (j : Fin d) :
    chart w hL n v t j = corner w hL n v j + L*(n:ℝ)⁻¹*t j := by
  unfold chart corner
  rw [Function.comp_apply,affine_coordinate,affine_coordinate,homothetyAffine_apply]
  change w j + L*(gridOrigin v j + (n:ℝ)⁻¹*t j) = _
  ring

theorem cell_image (q : GridCellLabel d n) :
    basisHull (bases w hL n hn) q =
      chart w hL n q.1 '' orderedUnitSimplex q.2 := by
  unfold basisHull bases
  rw [affineImageBasis_carrier]
  unfold gridBases gridCellBasis
  rw [← homothetyAffine_image_convexHull,convexHull_chainBasis_eq_orderedUnitSimplex,
    Set.image_image] <;> rfl

theorem box_image (hn' : 0 < n) (v : Fin d → Fin n) :
    chart w hL n v '' unitCube d = cube (corner w hL n v) (L*(n:ℝ)⁻¹) :=
  cube_image _ (mul_pos hL (gridScale_pos n hn')) _ (chart_coordinate w hL n v)

theorem cell_inside (q : GridCellLabel d n) :
    basisHull (bases w hL n hn) q ⊆ cube (corner w hL n q.1) (L*(n:ℝ)⁻¹) := by
  rw [cell_image,← box_image w hL n hn]
  exact image_mono (fun _ ht => ht.1)

/-- Testing the entire box selects all of its simplices together.
The equality is literal, even at grid walls and ties. -/
theorem box_coverage (v : Fin d → Fin n) :
    (⋃ σ : Equiv.Perm (Fin d), basisHull (bases w hL n hn) (v,σ)) =
      cube (corner w hL n v) (L*(n:ℝ)⁻¹) := by
  apply Set.Subset.antisymm
  · exact iUnion_subset (fun σ => cell_inside w hL n hn (v,σ))
  · rw [← box_image w hL n hn]
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨σ,hσ⟩ := exists_perm_antitone t
    refine mem_iUnion.mpr ⟨σ,?_⟩
    rw [cell_image]
    exact ⟨t,⟨ht,hσ⟩,rfl⟩

theorem cell_diameter (q : GridCellLabel d n) :
    diam (basisHull (bases w hL n hn) q) = Real.sqrt (d:ℝ)*(L*(n:ℝ)⁻¹) := by
  let h := L*(n:ℝ)⁻¹
  have hh : 0 < h := mul_pos hL (gridScale_pos n hn)
  let K := basisHull (bases w hL n hn) q
  have hbox := cell_inside w hL n hn q
  refine le_antisymm ?_ ?_
  · apply diam_le_of_forall_dist_le (mul_nonneg (Real.sqrt_nonneg _) hh.le)
    exact fun x hx y hy => cube_distance _ hh.le x (hbox hx) y (hbox hy)
  · have hb : Bornology.IsBounded K :=
      ((finite_range (bases w hL n hn q)).isCompact_convexHull ℝ).isBounded
    let f := chart w hL n q.1
    have hv (j : Fin (d+1)) : f (chainVertex q.2 j) ∈ K := by
      unfold K
      rw [cell_image]
      exact mem_image_of_mem _ (chainVertex_mem_orderedUnitSimplex q.2 j)
    have h0 : f 0 ∈ K := by simpa only [chainVertex_zero] using hv 0
    have h1 : f 1 ∈ K := by simpa only [chainVertex_last] using hv (Fin.last d)
    apply le_trans _ (dist_le_diam_of_mem hb h1 h0)
    apply diagonal_lower
    intro j
    unfold f
    rw [chart_coordinate,chart_coordinate]
    change (_ + L*(n:ℝ)⁻¹*1) - (_ + L*(n:ℝ)⁻¹*0) = _
    ring

/-- Any test on whole boxes selects a literal finite union of closed
cubes. The reverse inclusion uses all labels carrying a given box. -/
theorem selected_union {I : Type} [Fintype I] {h : ℝ}
    (b : I → AffineBasis (Fin (d+1)) ℝ (E d)) (box : I → Set (E d))
    (hgroup : ∀ i, (∃ c, box i = cube c h) ∧
      box i = ⋃ j, ⋃ (_ : box j = box i), basisHull b j)
    (keep : Set (E d) → Prop) :
    ∃ C : Set (E d), C.Finite ∧
      basisUnion (fun j : {i // keep (box i)} => b j.val) = ⋃ c ∈ C, cube c h := by
  let cornerOf : {i // keep (box i)} → E d := fun i => (hgroup i.val).1.choose
  have hc (i : {j // keep (box j)}) : cube (cornerOf i) h = box i.val :=
    (hgroup i.val).1.choose_spec.symm
  refine ⟨range cornerOf, finite_range cornerOf, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨cornerOf i,mem_iUnion.mpr ⟨mem_range_self i,?_⟩⟩
    rw [hc i,(hgroup i.val).2]
    exact mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨rfl,hi⟩⟩
  · intro x hx
    obtain ⟨c,hc'⟩ := mem_iUnion.mp hx
    obtain ⟨hmem,hin⟩ := mem_iUnion.mp hc'
    obtain ⟨i,rfl⟩ := hmem
    rw [hc i,(hgroup i.val).2] at hin
    obtain ⟨j,hj⟩ := mem_iUnion.mp hin
    obtain ⟨he,hxj⟩ := mem_iUnion.mp hj
    have hk : keep (box j) := by rw [he]; exact i.property
    exact mem_iUnion.mpr ⟨⟨j,hk⟩,hxj⟩

end ExactCube

open ExactCube

/-- Construct one finite cube grid for every prescribed dyadic side.
All original cells have the same exact diameter. The containing closed
box is part of the output so clearance can be tested on whole cubes. -/
theorem exact_cube_grids_grouped (hd : 0 < d) (S : Set (E d)) (hS : Bornology.IsBounded S) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ m : ℕ,
    ∃ (I : Type) (_inst : Fintype I) (b : I → AffineBasis (Fin (d+1)) ℝ (E d))
      (box : I → Set (E d)),
      (∀ i j, basisHull b i ∩ basisHull b j =
        convexHull ℝ (range (b i) ∩ range (b j))) ∧
      S ⊆ basisUnion b ∧
      (∀ i, Metric.diam (basisHull b i) = Real.sqrt (d:ℝ)*dyadic m ∧
        0 < physicalInradius (basisHull b i) ∧
        Metric.diam (basisHull b i)/physicalInradius (basisHull b i) ≤ κ ∧
        basisHull b i ⊆ box i ∧
        ∀ x ∈ box i, ∀ y ∈ box i, dist x y ≤ Real.sqrt (d:ℝ)*dyadic m) ∧
      ∀ i, (∃ c, box i = ExactCube.cube c (dyadic m)) ∧
        box i = ⋃ j, ⋃ (_ : box j = box i), basisHull b j := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨N,w,hN,hinside⟩ := enclosing_cube S hS
  have hL : 0 < (N:ℝ) := by exact_mod_cast hN
  let T := dilation d (N:ℝ) hL
  obtain ⟨a,b,ha,hb,hlo,hhi⟩ := distortion T
  obtain ⟨_,_,κ,_,_,hκ,hshape⟩ :=
    exists_grid_physical_shape_bounds d (F := E d) ha hb
  refine ⟨κ,hκ,?_⟩
  intro m
  let n := N*2^m
  have hn : 0 < n := by unfold n; positivity
  have he : (N:ℝ)*(n:ℝ)⁻¹ = dyadic m := resolution_scale hN m
  let box := fun q : GridCellLabel d n => cube (corner w hL n q.1) (dyadic m)
  have hcell (q : GridCellLabel d n) : basisHull (bases w hL n hn) q ⊆ box q := by
    simpa only [box,he] using cell_inside w hL n hn q
  refine ⟨GridCellLabel d n,inferInstance,bases w hL n hn,box,common_face w hL n hn,
    hinside.trans (interior_subset.trans (covers w hL n hn)),?_,?_⟩
  · intro q
    have hq := (hshape n hn q.1 q.2 T w hlo hhi).2.2.2.2
    refine ⟨?_,hq.1,hq.2,hcell q,cube_distance (corner w hL n q.1) (dyadic_pos m).le⟩
    rw [cell_diameter,he]
  · intro q
    refine ⟨⟨corner w hL n q.1,rfl⟩,?_⟩
    apply Set.Subset.antisymm
    · intro x hx
      have heq : (⋃ σ : Equiv.Perm (Fin d), basisHull (bases w hL n hn) (q.1,σ)) =
          box q := by simpa only [box,he] using box_coverage w hL n hn q.1
      obtain ⟨σ,hσ⟩ := mem_iUnion.mp (heq.symm.subset hx)
      exact mem_iUnion.mpr ⟨(q.1,σ),mem_iUnion.mpr ⟨rfl,hσ⟩⟩
    · exact iUnion_subset (fun j => iUnion_subset (fun hj => (hcell j).trans hj.subset))

/-- Metric-only projection for callers that need no group equality. -/
theorem exact_cube_grids (hd : 0 < d) (S : Set (E d)) (hS : Bornology.IsBounded S) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ m : ℕ,
    ∃ (I : Type) (_inst : Fintype I) (b : I → AffineBasis (Fin (d+1)) ℝ (E d))
      (box : I → Set (E d)),
      (∀ i j, basisHull b i ∩ basisHull b j =
        convexHull ℝ (range (b i) ∩ range (b j))) ∧
      S ⊆ basisUnion b ∧
      ∀ i, Metric.diam (basisHull b i) = Real.sqrt (d:ℝ)*dyadic m ∧
        0 < physicalInradius (basisHull b i) ∧
        Metric.diam (basisHull b i)/physicalInradius (basisHull b i) ≤ κ ∧
        basisHull b i ⊆ box i ∧
        ∀ x ∈ box i, ∀ y ∈ box i, dist x y ≤ Real.sqrt (d:ℝ)*dyadic m := by
  obtain ⟨κ,hκ,h⟩ := exact_cube_grids_grouped hd S hS
  refine ⟨κ,hκ,?_⟩
  intro m
  obtain ⟨I,hI,b,box,hf,hcov,hcells,_⟩ := h m
  exact ⟨I,hI,b,box,hf,hcov,hcells⟩

end RitzPk.Completion.Geometry
