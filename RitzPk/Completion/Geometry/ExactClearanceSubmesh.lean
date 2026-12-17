import RitzPk.Completion.Geometry.ClearanceBoundaryComparison
import RitzPk.Completion.Geometry.ExactCubeGrids

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Metric
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure ExactClearanceStage (Ω : TopologicalSpace.Opens (E d)) (h κ : ℝ) where
  domain : TopologicalSpace.Opens (E d)
  mesh : BoundaryFittedMesh domain
  compact : IsCompact (closure (domain : Set (E d)))
  strict : closure (domain : Set (E d)) ⊆ deepInterior (Ω : Set (E d)) h
  core : deepInterior (Ω : Set (E d)) ((1+Real.sqrt (d:ℝ))*h) ⊆ (domain : Set (E d))
  diameter : ∀ s : simplicialTopCells mesh.complex,
    diam (simplicialTopCellHull mesh.complex s) = Real.sqrt (d:ℝ)*h
  shape : mesh.ShapeBound κ
  cubeCover : ∃ C : Set (E d), C.Finite ∧
    closure (domain : Set (E d)) = ⋃ c ∈ C, ExactCube.cube c h

/-- A top-dimensional face of a finite basis union has to be the
entire vertex set of one of its generators. -/
theorem union_top_generator {I : Type*} [Fintype I]
    (b : I → AffineBasis (Fin (d+1)) ℝ (E d))
    (hc : ∀ i j, basisHull b i ∩ basisHull b j =
      convexHull ℝ (range (b i) ∩ range (b j)))
    (s : simplicialTopCells (basisUnionMesh b hc).complex) :
    ∃ i, simplicialTopCellHull (basisUnionMesh b hc).complex s = basisHull b i := by
  obtain ⟨_,i,hi⟩ := (simplicialComplexFromBases_mem_faces b hc s.val).mp s.property.1
  have hsub : s.val ⊆ basisCellVertices (b i) := by
    rw [← Finset.coe_subset,coe_basisCellVertices]
    exact hi
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [physicalBasisCellVertices_card,s.property.2])
  refine ⟨i,?_⟩
  change convexHull ℝ (s.val : Set (E d)) = convexHull ℝ (range (b i))
  rw [heq,coe_basisCellVertices]

theorem strict_box_stage {h κ : ℝ} (hh : 0 < h)
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    {I : Type} [Fintype I] (b : I → AffineBasis (Fin (d+1)) ℝ (E d))
    (box : I → Set (E d))
    (hc : ∀ i j, basisHull b i ∩ basisHull b j =
      convexHull ℝ (range (b i) ∩ range (b j)))
    (hcov : (Ω : Set (E d)) ⊆ basisUnion b)
    (hb : ∀ i, diam (basisHull b i) = Real.sqrt (d:ℝ)*h ∧
      0 < physicalInradius (basisHull b i) ∧
      diam (basisHull b i) / physicalInradius (basisHull b i) ≤ κ ∧
      basisHull b i ⊆ box i ∧
      ∀ x ∈ box i, ∀ y ∈ box i, dist x y ≤ Real.sqrt (d:ℝ)*h)
    (hgroup : ∀ i, (∃ c, box i = ExactCube.cube c h) ∧
      box i = ⋃ j, ⋃ (_ : box j = box i), basisHull b j) :
    Nonempty (ExactClearanceStage Ω h κ) := by
  let keep := fun i => box i ⊆ deepInterior (Ω : Set (E d)) h
  let B : {i // keep i} → AffineBasis (Fin (d+1)) ℝ (E d) := fun i => b i.val
  have hc' : ∀ i j, basisHull B i ∩ basisHull B j =
      convexHull ℝ (range (B i) ∩ range (B j)) := fun i j => hc i.val j.val
  let U := basisUnionOpen B
  let M := basisUnionMesh B hc'
  have hcl : closure (U : Set (E d)) = basisUnion B := basisUnion_regular B
  have htop (s : simplicialTopCells M.complex) :
      diam (simplicialTopCellHull M.complex s) = Real.sqrt (d:ℝ)*h ∧
      0 < physicalInradius (simplicialTopCellHull M.complex s) ∧
      diam (simplicialTopCellHull M.complex s) /
        physicalInradius (simplicialTopCellHull M.complex s) ≤ κ := by
    obtain ⟨i,hi⟩ := union_top_generator B hc' s
    change simplicialTopCellHull M.complex s = basisHull B i at hi
    rw [hi]
    exact ⟨(hb i.val).1,(hb i.val).2.1,(hb i.val).2.2.1⟩
  refine ⟨⟨U,M,?_,?_,?_,fun s => (htop s).1,fun s => (htop s).2,?_⟩⟩
  · rw [hcl]
    exact isCompact_iUnion (fun i => (finite_range (B i)).isCompact_convexHull ℝ)
  · rw [hcl]
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact i.property ((hb i.val).2.2.2.1 hi)
  · have hopen : IsOpen (deepInterior (Ω : Set (E d)) ((1+Real.sqrt (d:ℝ))*h)) :=
      Ω.isOpen.inter (isOpen_lt continuous_const (continuous_infDist_pt _))
    change _ ⊆ interior (basisUnion B)
    apply interior_maximal _ hopen
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx.1)
    have hdeep : h + Real.sqrt (d:ℝ)*h < infDist x (frontier (Ω : Set (E d))) := by
      simpa only [add_mul,one_mul] using hx.2
    have hi' : keep i := by
      intro y hy
      have hdist := (hb i).2.2.2.2 x ((hb i).2.2.2.1 hi) y hy
      have hnear : dist y x < infDist x (frontier (Ω : Set (E d))) := by
        rw [dist_comm]
        linarith [hdeep]
      have hyΩ := ball_subset_of_clearance hfront hx.1 (le_refl _) hnear
      have ht := infDist_le_infDist_add_dist
        (s := frontier (Ω : Set (E d))) (x := x) (y := y)
      exact ⟨hyΩ,by linarith [hdeep]⟩
    exact mem_iUnion.mpr ⟨⟨i,hi'⟩,hi⟩
  · obtain ⟨C,hC,hcover⟩ := ExactCube.selected_union b box hgroup
      (fun Z => Z ⊆ deepInterior (Ω : Set (E d)) h)
    exact ⟨C,hC,hcl.trans hcover⟩

theorem exterior_distance_eq_frontier (U : TopologicalSpace.Opens (E d))
    (hne : (U : Set (E d)).Nonempty) (hf : (frontier (U : Set (E d))).Nonempty)
    {y : E d} (hy : y ∉ (U : Set (E d))) :
    infDist y (frontier (U : Set (E d))) = infDist y (U : Set (E d)) := by
  apply le_antisymm
  · exact (le_infDist hne).mpr (fun _ hz => frontier_distance_le_inner_distance U hy hz)
  · have hclosed : IsClosed {z | infDist y (U : Set (E d)) ≤ dist y z} :=
      isClosed_le continuous_const (continuous_const.dist continuous_id)
    have hs : closure (U : Set (E d)) ⊆ {z | infDist y (U : Set (E d)) ≤ dist y z} :=
      closure_minimal (fun _ hz => infDist_le_dist_of_mem hz) hclosed
    exact (le_infDist hf).mpr (fun _ hz => hs (frontier_subset_closure hz))

end RitzPk.Completion.Geometry
