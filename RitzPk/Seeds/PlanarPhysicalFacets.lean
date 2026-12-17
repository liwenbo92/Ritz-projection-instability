import RitzPk.Seeds.PlanarClearance

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace RitzPk.PlanarGeometry
open Set RitzMain.Analysis.Sobolev
open scoped Classical BigOperators

/-- Opposite oriented edge orders in the complete finite triangle table. -/
theorem frameAdj_order : ∀ i j : Fin 18, frameAdjacent i j →
    ∃ a b : Fin 3, frameFaces i a=frameFaces j (b+1) ∧
      frameFaces i (a+1)=frameFaces j b := by decide +kernel

def edgeOrderFun (a : Fin 3) : Option (Fin 2)→Fin 3
  | none => a+2
  | some s => a+s.castLE (by omega)

def edgeOrder (a : Fin 3) : Option (Fin 2)≃Fin 3 :=
  Equiv.ofBijective (edgeOrderFun a) (by fin_cases a <;> decide)

def reverseEdgeOrder (a : Fin 3) : Option (Fin 2)≃Fin 3 :=
  (Equiv.swap (some 0) (some 1)).trans (edgeOrder a)

@[simp] theorem edgeOrder_zero (a : Fin 3) : edgeOrder a (some 0)=a := by
  simp [edgeOrder,edgeOrderFun]
@[simp] theorem edgeOrder_one (a : Fin 3) : edgeOrder a (some 1)=a+1 := rfl
@[simp] theorem reverseEdgeOrder_zero (a : Fin 3) : reverseEdgeOrder a (some 0)=a+1 := by
  simp [reverseEdgeOrder]
@[simp] theorem reverseEdgeOrder_one (a : Fin 3) : reverseEdgeOrder a (some 1)=a := by
  simp [reverseEdgeOrder]

variable (α u η ζ ε : ℝ) (hsg : FullSigns α u η ζ ε)

def vtx (i : Fin 18) (j : Fin 3) : Point := frameVertices α u η ζ ε (frameFaces i j)

theorem frameBasis_eval (i : Fin 18) (j : Fin 3) :
    frameBasis α u η ζ ε hsg i j=pairPlane (vtx α u η ζ ε i j) := by
  fin_cases i <;> rfl

include hsg in
theorem vtx_orientation (i : Fin 18) :
    0<orient (vtx α u η ζ ε i 0) (vtx α u η ζ ε i 1) (vtx α u η ζ ε i 2) := by
  have h:=fullFaces_positive_code (frameIndex i)
  have hs:=full_realizes_code α u η ζ ε hsg _ _ _ (by rw [h]; decide)
  have hp := realizesSign_pos hs h
  fin_cases i <;> exact hp

include hsg in
theorem vtx_orientation_cyclic (i : Fin 18) (a : Fin 3) :
    0<orient (vtx α u η ζ ε i a) (vtx α u η ζ ε i (a+1)) (vtx α u η ζ ε i (a+2)) := by
  have h:=vtx_orientation α u η ζ ε hsg i
  fin_cases a
  · exact h
  · change 0<orient (vtx α u η ζ ε i 1) (vtx α u η ζ ε i 2) (vtx α u η ζ ε i 0)
    rw [orient_cyclic]; exact h
  · change 0<orient (vtx α u η ζ ε i 2) (vtx α u η ζ ε i 0) (vtx α u η ζ ε i 1)
    rw [← orient_cyclic (vtx α u η ζ ε i 2) (vtx α u η ζ ε i 0) (vtx α u η ζ ε i 1)]
    exact h

theorem frameHull_cyclic (i : Fin 18) (a : Fin 3) :
    frameHull α u η ζ ε i=triangle (vtx α u η ζ ε i a) (vtx α u η ζ ε i (a+1))
      (vtx α u η ζ ε i (a+2)) := by
  fin_cases a
  · rfl
  · change triangle (vtx α u η ζ ε i 0) (vtx α u η ζ ε i 1) (vtx α u η ζ ε i 2) =
      triangle (vtx α u η ζ ε i 1) (vtx α u η ζ ε i 2) (vtx α u η ζ ε i 0)
    exact (triangle_cyclic _ _ _).symm
  · change triangle (vtx α u η ζ ε i 0) (vtx α u η ζ ε i 1) (vtx α u η ζ ε i 2) =
      triangle (vtx α u η ζ ε i 2) (vtx α u η ζ ε i 0) (vtx α u η ζ ε i 1)
    exact triangle_cyclic _ _ _

/-- Actual midpoint of every shared frame edge is in the open frame. -/
theorem frameEdge_midpoint_in_open (i j : Fin 18) (a b : Fin 3)
    (h₀:frameFaces i a=frameFaces j (b+1)) (h₁:frameFaces i (a+1)=frameFaces j b) :
    (1/2:ℝ)•frameBasis α u η ζ ε hsg i a+(1/2:ℝ)•frameBasis α u η ζ ε hsg i (a+1)∈
      (basisUnionOpen (frameBasis α u η ζ ε hsg):Set (E 2)) := by
  let A:=vtx α u η ζ ε i a
  let B:=vtx α u η ζ ε i (a+1)
  let C:=vtx α u η ζ ε i (a+2)
  let D:=vtx α u η ζ ε j (b+2)
  have he₀:vtx α u η ζ ε j b=B:=by simp [vtx,B,h₁]
  have he₁:vtx α u η ζ ε j (b+1)=A:=by simp [vtx,A,h₀]
  have hC:0<orient A B C:=vtx_orientation_cyclic α u η ζ ε hsg i a
  have hD:0<orient B A D:=by
    have h:=vtx_orientation_cyclic α u η ζ ε hsg j b
    rw [he₀,he₁] at h; exact h
  have hm:=two_triangles_midpoint_interior A B C D hC hD
  have hfi:triangle A B C=frameHull α u η ζ ε i:=(frameHull_cyclic α u η ζ ε i a).symm
  have hfj:triangle B A D=frameHull α u η ζ ε j:=by
    rw [frameHull_cyclic α u η ζ ε j b,he₀,he₁]
  rw [hfi,hfj] at hm
  have he:pairPlane ((1/2:ℝ)•A+(1/2:ℝ)•B)∈interior (pairPlane ''
      (frameHull α u η ζ ε i∪frameHull α u η ζ ε j)):=by
    change pairPlaneHomeomorph _ ∈ interior (pairPlaneHomeomorph ''
      (frameHull α u η ζ ε i ∪ frameHull α u η ζ ε j))
    rw [← pairPlaneHomeomorph.image_interior]
    exact ⟨_,hm,rfl⟩
  rw [Set.image_union,← frameBasis_hull α u η ζ ε hsg i,← frameBasis_hull α u η ζ ε hsg j] at he
  have hsub: basisHull (frameBasis α u η ζ ε hsg) i∪basisHull (frameBasis α u η ζ ε hsg) j⊆
      basisUnion (frameBasis α u η ζ ε hsg):=
    union_subset (subset_iUnion _ i) (subset_iUnion _ j)
  simpa [A,B,frameBasis_eval,map_add,map_smul] using! interior_mono hsub he

theorem centroid_two_eq (p : Fin 2→E 2) :
    Finset.univ.centroid ℝ p=(1/2:ℝ)•p 0+(1/2:ℝ)•p 1 := by
  rw [Finset.centroid_def,Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)]
  simp [Fin.sum_univ_two,Finset.centroidWeights_apply]

/-- Literal shared-edge analytic link on the indexed actual frame. -/
theorem physicalFrame_edge_link (i j : Fin 18) (h : frameAdjacent i j) :
    InteriorFacetLink (basisUnionOpen (frameBasis α u η ζ ε hsg))
      (basisHull (frameBasis α u η ζ ε hsg)) i j := by
  obtain ⟨a,b,h₀,h₁⟩:=frameAdj_order i j h
  let B:=(frameBasis α u η ζ ε hsg i).reindex (edgeOrder a).symm
  let B':=(frameBasis α u η ζ ε hsg j).reindex (reverseEdgeOrder b).symm
  have hrange:range B=range (frameBasis α u η ζ ε hsg i):=by
    simp [B,AffineBasis.reindex_apply,← Set.range_comp]
  have hrange':range B'=range (frameBasis α u η ζ ε hsg j):=by
    simp [B',AffineBasis.reindex_apply,← Set.range_comp]
  have hs(s : Fin 2):B (some s)=B' (some s):=by
    fin_cases s <;> simp [B,B',AffineBasis.reindex_apply,frameBasis_eval,vtx,h₀,h₁]
  have hdisj:Disjoint (interior (basisHull (frameBasis α u η ζ ε hsg) i))
      (interior (basisHull (frameBasis α u η ζ ε hsg) j)):=
    (filled_cell_interior_disjoint α u η ζ ε hsg (frameIndex i) (frameIndex j)
      (by intro he; exact frameAdjacent_ne h (Fin.ext (congrArg (Fin.val : Fin 22 → ℕ) he)))).mono_right interior_subset
  have hm:Finset.univ.centroid ℝ (fun s:Fin 2=>B (some s))∈
      basisUnionOpen (frameBasis α u η ζ ε hsg):=by
    rw [centroid_two_eq]
    simpa [B,AffineBasis.reindex_apply] using frameEdge_midpoint_in_open α u η ζ ε hsg i j a b h₀ h₁
  exact interiorFacetLink_of_shared_bases _ _ i j (frameAdjacent_ne h) B B'
    (by rw [hrange]; rfl) (by rw [hrange']; rfl) hs hdisj hm

/-- The geometric frame now has a connected actual full-facet graph.
The later final PhysicalFrameGeometry adapter must identify its Cell
type with these same 18 physical top cells. -/
theorem physicalFrame_facet_connected (i j : Fin 18) :
    Relation.ReflTransGen (InteriorFacetLink (basisUnionOpen (frameBasis α u η ζ ε hsg))
      (basisHull (frameBasis α u η ζ ε hsg))) i j := by
  have h:=frame_graph_connected i j
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (physicalFrame_edge_link α u η ζ ε hsg _ _ hstep)

end RitzPk.PlanarGeometry
