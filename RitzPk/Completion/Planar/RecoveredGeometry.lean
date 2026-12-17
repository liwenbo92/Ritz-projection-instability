import RitzPk.Completion.Planar.GeometryData
import RitzPk.Seeds.PlanarEnclosedFrame

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open RitzPk.PlanarGeometry
open scoped Classical BigOperators

@[simp] theorem ofPoint_eq_pairPlane (x : Point) : ofPoint x = pairPlane x := rfl

/-- The positivity contract supplies the exact two recovered similarities. -/
theorem recoveredRatioConditions (alpha : ℝ) (p : Parameters) (hp : Positive alpha p) :
    0 < ratioCentral p.epsilon ∧
      0 < ratioReceiver alpha p.u p.eta p.zeta p.epsilon ∧
      ratioCentral p.epsilon + ratioReceiver alpha p.u p.eta p.zeta p.epsilon < 1 :=
  ratio_sum_lt_one alpha p.u p.eta p.zeta p.epsilon
    hp.alpha_pos (by linarith [hp.alpha_lt]) hp.u_pos hp.u_lt
    hp.eta_pos (by linarith [hp.eta_lt]) hp.zeta_pos hp.zeta_lt
    hp.epsilon_pos hp.epsilon_lt

/-- Exact range comparison with the first two cells of the recovered
enclosing mesh. This supplies injective cap indices without changing the cap. -/
theorem ordinaryBasis_range_enclosure (u : ℝ) (hu : 0 < u) (hu' : u < 1/8)
    (i : Fin 2) :
    range (ordinaryBasis u hu (by linarith) i) =
      range (enclosureCellBasis u hu hu' (oldCapIndex i)) := by
  apply congrArg Set.range
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem ordinaryBasis_ranges_injective (u : ℝ) (hu : 0 < u) (hu' : u < 1/8) :
    Function.Injective (fun i => range (ordinaryBasis u hu (by linarith) i)) := by
  intro i j hij
  have he : oldCapIndex i = oldCapIndex j :=
    enclosureRanges_injective u hu hu' (by
      dsimp only
      rw [← ordinaryBasis_range_enclosure u hu hu' i,
        ← ordinaryBasis_range_enclosure u hu hu' j]
      exact hij)
  exact Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) he)

theorem collarBasis_ranges_injective (u : ℝ) (hu : 0 < u) (hu' : u < 1/8) :
    Function.Injective (fun i => range (collarBasis u hu hu' i)) := by
  intro i j hij
  have he : RitzPk.PlanarGeometry.collarIndex i = RitzPk.PlanarGeometry.collarIndex j :=
    enclosureRanges_injective u hu hu' hij
  have hv := congrArg Fin.val he
  apply Fin.ext
  change i.val + 2 = j.val + 2 at hv
  omega

/-- The current F,U,V,B order is the recovered cyclic root-edge order
1,0,3,2. The orientation of U is reversed; its full closed edge is unchanged. -/
def recoveredRootEdgeOrder : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (fun i => (![1,0,3,2] : Fin 4 → Fin 4) i) (by decide)

def recoveredRootEdge (p : Parameters) (e : Fin 4) : Finset (E 2) :=
  {ofPoint (parent p.u (edgeVertices e 0)),
    ofPoint (parent p.u (edgeVertices e 1))}

theorem recoveredRootEdge_eq (p : Parameters) (e : Fin 4) :
    recoveredRootEdge p e = actualRootEdges p.u (recoveredRootEdgeOrder e) := by
  ext x
  fin_cases e <;>
    simp [recoveredRootEdge, actualRootEdges, recoveredRootEdgeOrder,
      edgeVertices, or_comm]

/-- Every strict point of the common edge is interior to the two-cell
union. This is stronger than the inherited midpoint assertion. -/
theorem two_triangles_strict_edge_interior (a b c d : Point)
    (hc : 0 < orient a b c) (hd : 0 < orient b a d)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1-t) • a + t • b ∈ interior (triangle a b c ∪ triangle b a d) := by
  apply two_triangles_open_near_shared hc hd
  · rw [orient_affine _ _ _ _ _ _ (by ring),
      orient_cyclic a b c, orient_self_first]
    simpa only [mul_zero, add_zero] using mul_pos (sub_pos.mpr ht.2) hc
  · rw [orient_affine _ _ _ _ _ _ (by ring), orient_self_last]
    have he : orient c a b = orient a b c := by rw [orient_cyclic c a b]
    rw [he]
    simpa only [mul_zero, zero_add] using mul_pos ht.1 hc
  · rw [orient_affine _ _ _ _ _ _ (by ring),
      orient_self_first, orient_cyclic b a d]
    simpa only [mul_zero, zero_add] using mul_pos ht.1 hd
  · rw [orient_affine _ _ _ _ _ _ (by ring), orient_self_last]
    have he : orient d b a = orient b a d := by rw [orient_cyclic d b a]
    rw [he]
    simpa only [mul_zero, add_zero] using mul_pos (sub_pos.mpr ht.2) hd

/-- The strict edge statement is transported into the same Euclidean
frame used by the physical finite element mesh. -/
theorem recoveredFrameEdge_point_in_open
    (alpha u eta zeta epsilon : ℝ) (hsg : FullSigns alpha u eta zeta epsilon)
    (i j : Fin 18) (a b : Fin 3)
    (h₀ : frameFaces i a = frameFaces j (b+1))
    (h₁ : frameFaces i (a+1) = frameFaces j b)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1-t) • frameBasis alpha u eta zeta epsilon hsg i a +
      t • frameBasis alpha u eta zeta epsilon hsg i (a+1) ∈
      (basisUnionOpen (frameBasis alpha u eta zeta epsilon hsg) : Set (E 2)) := by
  let A := vtx alpha u eta zeta epsilon i a
  let B := vtx alpha u eta zeta epsilon i (a+1)
  let C := vtx alpha u eta zeta epsilon i (a+2)
  let D := vtx alpha u eta zeta epsilon j (b+2)
  have he₀ : vtx alpha u eta zeta epsilon j b = B := by simp [vtx, B, h₁]
  have he₁ : vtx alpha u eta zeta epsilon j (b+1) = A := by simp [vtx, A, h₀]
  have hC : 0 < orient A B C := vtx_orientation_cyclic alpha u eta zeta epsilon hsg i a
  have hD : 0 < orient B A D := by
    have h := vtx_orientation_cyclic alpha u eta zeta epsilon hsg j b
    rw [he₀, he₁] at h
    exact h
  have hm := two_triangles_strict_edge_interior A B C D hC hD t ht
  have hfi : triangle A B C = frameHull alpha u eta zeta epsilon i :=
    (frameHull_cyclic alpha u eta zeta epsilon i a).symm
  have hfj : triangle B A D = frameHull alpha u eta zeta epsilon j := by
    rw [frameHull_cyclic alpha u eta zeta epsilon j b, he₀, he₁]
  rw [hfi, hfj] at hm
  have he : pairPlane ((1-t) • A + t • B) ∈ interior (pairPlane ''
      (frameHull alpha u eta zeta epsilon i ∪ frameHull alpha u eta zeta epsilon j)) := by
    change pairPlaneHomeomorph _ ∈ interior (pairPlaneHomeomorph ''
      (frameHull alpha u eta zeta epsilon i ∪ frameHull alpha u eta zeta epsilon j))
    rw [← pairPlaneHomeomorph.image_interior]
    exact ⟨_, hm, rfl⟩
  rw [Set.image_union, ← frameBasis_hull alpha u eta zeta epsilon hsg i,
    ← frameBasis_hull alpha u eta zeta epsilon hsg j] at he
  have hsub : basisHull (frameBasis alpha u eta zeta epsilon hsg) i ∪
      basisHull (frameBasis alpha u eta zeta epsilon hsg) j ⊆
      basisUnion (frameBasis alpha u eta zeta epsilon hsg) :=
    union_subset (subset_iUnion _ i) (subset_iUnion _ j)
  simpa [A, B, frameBasis_eval, map_add, map_smul] using! interior_mono hsub he

/-- The exact recovered geometry, before any degree or spectral choice. -/
def recoveredGeometry (alpha : ℝ) (p : Parameters) (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (hcov : parentBody p.u =
      (⋃ i : Fin 18, frameHull alpha p.u p.eta p.zeta p.epsilon i) ∪
        centralCapBody alpha p.u p.eta p.epsilon ∪
        placedReceiverCapBody alpha p.u p.eta p.zeta p.epsilon) : PhysicalFrameGeometry 2 :=
  enclosedPlanarFrame alpha p.u p.eta p.zeta p.epsilon hp.u_pos hp.u_lt
    hsg (recoveredRatioConditions alpha p hp) hcov

section Model
variable (alpha : ℝ) (p : Parameters) (hp : Positive alpha p)
variable (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
variable (hcov : parentBody p.u =
  (⋃ i : Fin 18, frameHull alpha p.u p.eta p.zeta p.epsilon i) ∪
    centralCapBody alpha p.u p.eta p.epsilon ∪
    placedReceiverCapBody alpha p.u p.eta p.zeta p.epsilon)

local notation "G" => recoveredGeometry alpha p hp hsg hcov
local notation "hr" => recoveredRatioConditions alpha p hp
local notation "frameLabel" =>
  enclosedFrameCellEquiv alpha p.u p.eta p.zeta p.epsilon hp.u_pos hp.u_lt hsg hr hcov

def recoveredTraceGeometry : (G).TraceGeometry :=
  enclosedPlanarTrace alpha p.u p.eta p.zeta p.epsilon hp.u_pos hp.u_lt hsg hr hcov
    ⟨hp.alpha_pos.le, by linarith [hp.alpha_lt]⟩

def recoveredCapIndex : Fin 2 ≃ (G).CapCell :=
  basisTopEquiv (ordinaryBasis p.u hp.u_pos (by linarith [hp.u_lt]))
    (ordinaryBasis_inter p.u hp.u_pos (by linarith [hp.u_lt])
      alpha p.eta p.zeta p.epsilon hsg hr)
    (ordinaryBasis_ranges_injective p.u hp.u_pos hp.u_lt)

def recoveredCollarIndex : Fin 7 ≃ simplicialTopCells (G).collarMesh.complex :=
  basisTopEquiv (collarBasis p.u hp.u_pos hp.u_lt)
    (collarBasis_inter p.u hp.u_pos hp.u_lt)
    (collarBasis_ranges_injective p.u hp.u_pos hp.u_lt)

theorem recoveredFrameCells_eq (i : Fin 18) :
    (G).cells (frameLabel i) = frameTriangle alpha p i := by
  refine Eq.trans (enclosedFrameCell_hull alpha p.u p.eta p.zeta p.epsilon
    hp.u_pos hp.u_lt hsg hr hcov i) ?_
  unfold basisHull frameTriangle
  apply congrArg (convexHull ℝ)
  apply congrArg Set.range
  funext j
  exact frameBasis_eval alpha p.u p.eta p.zeta p.epsilon hsg i j

theorem recoveredCapCells_eq (i : Fin 2) :
    (G).capCells (recoveredCapIndex alpha p hp hsg hcov i) = capTriangle p i := by
  change simplicialTopCellHull
      (basisUnionMesh (ordinaryBasis p.u hp.u_pos (by linarith [hp.u_lt]))
        (ordinaryBasis_inter p.u hp.u_pos (by linarith [hp.u_lt])
          alpha p.eta p.zeta p.epsilon hsg hr)).complex
      (basisTopIndex _ _ i) = capTriangle p i
  rw [basisTopIndex_hull] <;> rfl

theorem recoveredParent_eq :
    ((G).parent : Set (E 2)) = interior (⋃ i, capTriangle p i) := by
  rfl

theorem recoveredBoundary_eq : (G).Boundary =
    ⋃ e : Fin 4, convexHull ℝ (recoveredRootEdge p e : Set (E 2)) := by
  change frontier (basisUnionOpen (ordinaryBasis p.u hp.u_pos (by linarith [hp.u_lt])) : Set (E 2)) = _
  rw [ordinary_frontier_eq_edges p.u hp.u_pos hp.u_lt
    alpha p.eta p.zeta p.epsilon hsg hr]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨recoveredRootEdgeOrder.symm i, ?_⟩
    rw [recoveredRootEdge_eq, recoveredRootEdgeOrder.apply_symm_apply]
    exact hi
  · intro hx
    obtain ⟨e, he⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨recoveredRootEdgeOrder e, ?_⟩
    rwa [recoveredRootEdge_eq] at he

theorem recoveredEdge_mem (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    edgePoint p e t ∈ (G).Boundary := by
  rw [recoveredBoundary_eq]
  refine mem_iUnion.mpr ⟨e, ?_⟩
  have h0 : ofPoint (parent p.u (edgeVertices e 0)) ∈
      convexHull ℝ (recoveredRootEdge p e : Set (E 2)) :=
    subset_convexHull ℝ _ (by simp [recoveredRootEdge])
  have h1 : ofPoint (parent p.u (edgeVertices e 1)) ∈
      convexHull ℝ (recoveredRootEdge p e : Set (E 2)) :=
    subset_convexHull ℝ _ (by simp [recoveredRootEdge])
  exact (convex_convexHull ℝ _) h0 h1
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)

theorem recoveredEdge_cover (x : (G).Boundary) :
    ∃ e t, t ∈ Icc (0 : ℝ) 1 ∧ edgePoint p e t = x.val := by
  have hx := (recoveredBoundary_eq alpha p hp hsg hcov).subset x.property
  obtain ⟨e, he⟩ := mem_iUnion.mp hx
  have hs : x.val ∈ segment ℝ (ofPoint (parent p.u (edgeVertices e 0)))
      (ofPoint (parent p.u (edgeVertices e 1))) := by
    simpa only [recoveredRootEdge, Finset.coe_insert, Finset.coe_singleton,
      convexHull_pair] using he
  rw [segment_eq_image_lineMap] at hs
  obtain ⟨t, ht, heq⟩ := hs
  exact ⟨e, t, ht, by simpa only [edgePoint, AffineMap.lineMap_apply_module] using heq⟩

/-- One combinatorial edge gives a literal face of the actual mesh, with
all its non-endpoint points in the actual open frame. -/
theorem recoveredFrame_edge (i j : Fin 18) (hij : frameAdjacent i j) :
    ∃ e : Finset (E 2), e ∈ (G).frameMesh.complex.faces ∧ e.card = 2 ∧
      e ⊆ (frameLabel i).val ∧ e ⊆ (frameLabel j).val ∧
      (convexHull ℝ (e : Set (E 2)) \ (e : Set (E 2))) ⊆ ((G).frame : Set (E 2)) := by
  obtain ⟨a, b, h₀, h₁⟩ := frameAdj_order i j hij
  let B := frameBasis alpha p.u p.eta p.zeta p.epsilon hsg
  let e : Finset (E 2) := {B i a, B i (a+1)}
  have heA : B i a = B j (b+1) := by
    simp only [B, frameBasis_eval, vtx, h₀]
  have heB : B i (a+1) = B j b := by
    simp only [B, frameBasis_eval, vtx, h₁]
  have hleft : (e : Set (E 2)) ⊆ range (B i) := by
    intro x hx
    have hh : x = B i a ∨ x = B i (a+1) := by simpa [e] using hx
    rcases hh with rfl | rfl
    · exact mem_range_self a
    · exact mem_range_self (a+1)
  have hright : (e : Set (E 2)) ⊆ range (B j) := by
    intro x hx
    have hh : x = B i a ∨ x = B i (a+1) := by simpa [e] using hx
    rcases hh with rfl | rfl
    · rw [heA]
      exact mem_range_self (b+1)
    · rw [heB]
      exact mem_range_self b
  have hne : B i a ≠ B i (a+1) := (B i).ind.injective.ne (by fin_cases a <;> decide)
  refine ⟨e, ?_, by simp [e, hne], ?_, ?_, ?_⟩
  · exact (simplicialComplexFromBases_mem_faces B
      (frameBasis_inter alpha p.u p.eta p.zeta p.epsilon hsg) e).mpr
      ⟨by simp [e], i, hleft⟩
  · change e ⊆ basisCellVertices (B i)
    intro x hx
    change x ∈ (basisCellVertices (B i) : Set (E 2))
    rw [coe_basisCellVertices]
    exact hleft hx
  · change e ⊆ basisCellVertices (B j)
    intro x hx
    change x ∈ (basisCellVertices (B j) : Set (E 2))
    rw [coe_basisCellVertices]
    exact hright hx
  · intro x hx
    have hs : x ∈ segment ℝ (B i a) (B i (a+1)) := by
      simpa only [e, Finset.coe_insert, Finset.coe_singleton, convexHull_pair] using hx.1
    rw [segment_eq_image_lineMap] at hs
    obtain ⟨t, ht, heq⟩ := hs
    have ht0 : t ≠ 0 := by
      intro ht0
      subst t
      apply hx.2
      have hx0 : B i a = x := by simpa [AffineMap.lineMap_apply_module] using heq
      rw [← hx0]
      simp [e]
    have ht1 : t ≠ 1 := by
      intro ht1
      subst t
      apply hx.2
      have hx1 : B i (a+1) = x := by simpa [AffineMap.lineMap_apply_module] using heq
      rw [← hx1]
      simp [e]
    have hti : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    rw [← heq]
    simpa only [AffineMap.lineMap_apply_module] using!
      recoveredFrameEdge_point_in_open alpha p.u p.eta p.zeta p.epsilon hsg
        i j a b h₀ h₁ t hti

theorem recoveredWholeFacet_connected (i j : (G).Cell) :
    Relation.ReflTransGen
      (fun i j : (G).Cell => ∃ e : Finset (E 2),
        e ∈ (G).frameMesh.complex.faces ∧ e.card = 2 ∧ e ⊆ i.val ∧ e ⊆ j.val ∧
        (convexHull ℝ (e : Set (E 2)) \ (e : Set (E 2))) ⊆ ((G).frame : Set (E 2))) i j := by
  let label := frameLabel
  have path (a b : Fin 18) (h : Relation.ReflTransGen frameAdjacent a b) :
      Relation.ReflTransGen
        (fun i j : (G).Cell => ∃ e : Finset (E 2),
          e ∈ (G).frameMesh.complex.faces ∧ e.card = 2 ∧ e ⊆ i.val ∧ e ⊆ j.val ∧
          (convexHull ℝ (e : Set (E 2)) \ (e : Set (E 2))) ⊆ ((G).frame : Set (E 2)))
        (label a) (label b) := by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
        exact ih.tail (recoveredFrame_edge alpha p hp hsg hcov _ _ hstep)
  simpa only [label.apply_symm_apply] using
    path (label.symm i) (label.symm j) (frame_graph_connected _ _)

/-- All existing physical model fields are supplied by the recovered
construction and the exact adapters above. No spectral field is assumed. -/
def recoveredPhysicalModel : PhysicalModel alpha p where
  positive := hp
  geometry := G
  traceGeometry := recoveredTraceGeometry alpha p hp hsg hcov
  childIndex := Equiv.refl (Fin 2)
  frameIndex := frameLabel
  frameCells_eq := recoveredFrameCells_eq alpha p hp hsg hcov
  capIndex := recoveredCapIndex alpha p hp hsg hcov
  capCells_eq := recoveredCapCells_eq alpha p hp hsg hcov
  collarIndex := recoveredCollarIndex alpha p hp hsg hcov
  parent_eq := recoveredParent_eq alpha p hp hsg hcov
  central_ratio := by
    change (planarChild alpha p.u p.eta p.zeta p.epsilon hr 0).ratio = _
    rw [planarChild_zero] <;> rfl
  receiver_ratio := by
    change (planarChild alpha p.u p.eta p.zeta p.epsilon hr 1).ratio = _
    rw [planarChild_one] <;> rfl
  central_vertices := by
    intro i
    change (planarChild alpha p.u p.eta p.zeta p.epsilon hr 0).apply
      (pairPlane (parent p.u i)) = pairPlane (centralChild alpha p.u p.eta p.epsilon i)
    rw [planarChild_zero]
    exact centralSimilarity_vertex alpha p.u p.eta p.zeta p.epsilon hr i
  receiver_vertices := by
    intro i
    change (planarChild alpha p.u p.eta p.zeta p.epsilon hr 1).apply
      (pairPlane (parent p.u i)) =
      pairPlane (placement alpha p.u p.eta p.epsilon (receiverChild p.u p.eta p.zeta i))
    rw [planarChild_one]
    exact receiverSimilarity_vertex alpha p.u p.eta p.zeta p.epsilon hr i
  edge_mem := recoveredEdge_mem alpha p hp hsg hcov
  edge_cover := recoveredEdge_cover alpha p hp hsg hcov
  anchor_eq := by
    change AffineMap.lineMap (pairPlane (parent p.u 1)) (pairPlane (parent p.u 2)) alpha =
      (1-alpha) • pairPlane (parent p.u 1) + alpha • pairPlane (parent p.u 2)
    rw [AffineMap.lineMap_apply_module]
  compactCells := by
    intro i
    let label := frameLabel
    obtain ⟨a, rfl⟩ := label.surjective i
    change IsCompact ((G).cells (frameLabel a))
    rw [recoveredFrameCells_eq]
    unfold frameTriangle
    exact (finite_range _).isCompact_convexHull ℝ
  capConnected := enclosedCap_incidence_connected alpha p.u p.eta p.zeta p.epsilon
    hp.u_pos hp.u_lt hsg hr hcov
  facetConnected := recoveredWholeFacet_connected alpha p hp hsg hcov
  outerVertices := enclosingBasis p.u hp.u_pos hp.u_lt
  outerIndependent := (enclosingBasis p.u hp.u_pos hp.u_lt).ind
  outerHull := enclosing_closure p.u hp.u_pos hp.u_lt
  outerActual := enclosing_actual p.u hp.u_pos hp.u_lt

/-- The constructed model also retains the recovered genuine analytic
two-sided facet links. This is distinct from its whole-edge field. -/
theorem recoveredPhysicalModel_analytic_facets
    (i j : (recoveredPhysicalModel alpha p hp hsg hcov).geometry.Cell) :
    Relation.ReflTransGen
      (InteriorFacetLink (recoveredPhysicalModel alpha p hp hsg hcov).geometry.frame
        (recoveredPhysicalModel alpha p hp hsg hcov).geometry.cells) i j :=
  enclosedFrame_facet_connected alpha p.u p.eta p.zeta p.epsilon
    hp.u_pos hp.u_lt hsg hr hcov i j

end Model
end RitzPk.Completion.Planar
