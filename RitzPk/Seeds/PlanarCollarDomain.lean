import RitzPk.Seeds.PlanarEnclosure
import RitzPk.Geometry.IndexedBasisGeometry

/-! The seven-cell collar is an actual boundary-fitted mesh of the
open enclosing triangle minus the CLOSED nonconvex parent. Whole-edge
matching uses the literal cap boundary, not a refinement of that boundary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace RitzPk.PlanarGeometry
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open scoped Classical
variable (u : ℝ) (hu : 0<u) (hu' : u<1/8)

theorem collarLabels_injective : Function.Injective collarLabels := by decide +kernel

theorem enclosureRanges_injective : Function.Injective (fun i=>range (enclosureCellBasis u hu hu' i)) := by
  intro i j he
  dsimp only at he
  rw [enclosureCell_range,enclosureCell_range] at he
  apply collarLabels_injective
  apply Finset.Subset.antisymm
  · intro a ha
    obtain ⟨b,hb,hab⟩ := he ▸ (show enclosureVertex u a∈enclosureVertex u '' (collarLabels i : Set (Fin 7)) from ⟨a,ha,rfl⟩)
    exact (enclosureVertex_injective u hu hu' hab) ▸ hb
  · intro a ha
    obtain ⟨b,hb,hab⟩ := he.symm ▸ (show enclosureVertex u a∈enclosureVertex u '' (collarLabels j : Set (Fin 7)) from ⟨a,ha,rfl⟩)
    exact (enclosureVertex_injective u hu hu' hab) ▸ hb

def oldCapIndex (i : Fin 2) : Fin 9 := ⟨i.val,by omega⟩

theorem enclosure_ordinary_hull (i : Fin 2) :
    basisHull (enclosureCellBasis u hu hu') (oldCapIndex i)=basisHull (ordinaryBasis u hu (by linarith)) i := by
  rw [basisHull,basisHull,triple_range,triple_range]
  fin_cases i <;> rfl

/-- Interior of either subfamily avoids the entire other closed family.
A neighborhood of a point in a foreign full cell meets its interior;
that contradicts the exact pairwise full-cell separation. -/
theorem collar_avoids_closed_parent : Disjoint (interior (basisUnion (collarBasis u hu hu')))
    (basisUnion (ordinaryBasis u hu (by linarith))) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩:=mem_iUnion.mp hy
  rw [← enclosure_ordinary_hull u hu hu' i] at hi
  have hcl:x∈closure (interior (basisHull (enclosureCellBasis u hu hu') (oldCapIndex i))):=by
    rwa [basisHull_regular]
  obtain ⟨y,hyC,hyP⟩:=mem_closure_iff.1 hcl (interior (basisUnion (collarBasis u hu hu'))) isOpen_interior hx
  obtain ⟨j,hj⟩:=mem_iUnion.mp (interior_subset hyC)
  have hn:oldCapIndex i≠collarIndex j:=by intro h; have h':=congrArg Fin.val h; simp [oldCapIndex,collarIndex] at h'; omega
  exact Set.disjoint_left.mp
    (basisHull_interior_disjoint (enclosureCellBasis u hu hu') (enclosureCell_inter u hu hu')
      (enclosureRanges_injective u hu hu') _ _ hn) hyP hj

theorem parent_avoids_closed_collar : Disjoint (interior (basisUnion (ordinaryBasis u hu (by linarith))))
    (basisUnion (collarBasis u hu hu')) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj⟩:=mem_iUnion.mp hy
  have hcl:x∈closure (interior (basisHull (enclosureCellBasis u hu hu') (collarIndex j))):=by
    rwa [basisHull_regular]
  obtain ⟨y,hyP,hyC⟩:=mem_closure_iff.1 hcl (interior (basisUnion (ordinaryBasis u hu (by linarith)))) isOpen_interior hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp (interior_subset hyP)
  rw [← enclosure_ordinary_hull u hu hu' i] at hi
  have hn:collarIndex j≠oldCapIndex i:=by intro h; have h':=congrArg Fin.val h; simp [oldCapIndex,collarIndex] at h'; omega
  exact Set.disjoint_left.mp
    (basisHull_interior_disjoint (enclosureCellBasis u hu hu') (enclosureCell_inter u hu hu')
      (enclosureRanges_injective u hu hu') _ _ hn) hyC hi

theorem planarCollar_open_eq : (basisUnionOpen (collarBasis u hu hu') : Set (E 2))=
    (enclosingOpen u hu hu' : Set (E 2))\closure (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2)) := by
  change interior (basisUnion (collarBasis u hu hu'))=interior (convexHull ℝ (range (enclosingBasis u hu hu')))\_
  rw [show closure (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2))=basisUnion (ordinaryBasis u hu (by linarith)) from basisUnion_regular _]
  apply interior_union_remove _ _ _ (basisUnion_closed _ ) _ (collar_avoids_closed_parent u hu hu')
  rw [enclosure_cover,enclosure_old_cap u hu hu',union_comm]

/-- All four original vertices lie strictly in the outer triangle.
Strict side tests hold uniformly in the admitted u interval. -/
theorem originalVertex_inside_enclosing (i : Fin 4) : pairPlane (parent u i) ∈ enclosingOpen u hu hu' := by
  let j : Fin 7:=⟨i.val,by omega⟩
  have hcode : collarCode 4 5 j=1 ∧ collarCode 5 6 j=1 ∧ collarCode 6 4 j=1 := by dsimp [j]; fin_cases i <;> decide
  have ho:=realizesSign_pos (collar_realizes_code u hu hu' 4 5 6) (by decide)
  have h1:=realizesSign_pos (collar_realizes_code u hu hu' 4 5 j) hcode.1
  have h2:=realizesSign_pos (collar_realizes_code u hu hu' 5 6 j) hcode.2.1
  have h3:=realizesSign_pos (collar_realizes_code u hu hu' 6 4 j) hcode.2.2
  have hx:=triangle_pos_sides_interior ho h1 h2 h3
  have he : parent u i = collarVertex u j := by dsimp [j]; fin_cases i <;> rfl
  rw [he]
  change pairPlaneHomeomorph (collarVertex u j) ∈ interior (convexHull ℝ (range (enclosingBasis u hu hu')))
  rw [enclosingHull_eq]
  change pairPlaneHomeomorph (collarVertex u j) ∈ interior (pairPlaneHomeomorph '' _)
  rw [← pairPlaneHomeomorph.image_interior]
  exact ⟨_,hx,rfl⟩

theorem ordinary_compact_in_enclosing : closure (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2)) ⊆
    (enclosingOpen u hu hu':Set (E 2)) := by
  rw [show closure (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2))=basisUnion (ordinaryBasis u hu (by linarith)) from basisUnion_regular _]
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  have hconv : Convex ℝ (enclosingOpen u hu hu' : Set (E 2)) := (convex_convexHull ℝ _).interior
  exact convexHull_min (by rintro _ ⟨j,rfl⟩; exact originalVertex_inside_enclosing u hu hu' (parentCapFaces i j)) hconv hi

theorem enclosing_bounded : Bornology.IsBounded (enclosingOpen u hu hu':Set (E 2)) :=
  (((finite_range (enclosingBasis u hu hu')).isCompact_convexHull ℝ).isBounded).subset interior_subset

theorem enclosing_closure : closure (enclosingOpen u hu hu':Set (E 2))=convexHull ℝ (range (enclosingBasis u hu hu')) := by
  change closure (interior (convexHull ℝ (range (enclosingBasis u hu hu'))))=_
  exact basisHull_regular (fun _ : Unit=>enclosingBasis u hu hu') ()

theorem enclosing_convex_closure : Convex ℝ (closure (enclosingOpen u hu hu':Set (E 2))) := by
  rw [enclosing_closure]; exact convex_convexHull ℝ _

theorem enclosing_actual : (enclosingOpen u hu hu':Set (E 2))=interior (closure (enclosingOpen u hu hu':Set (E 2))) := by
  rw [enclosing_closure]; rfl

def collarEdgeOwner : Fin 4→Fin 7 := ![2,4,0,0]

theorem collarEdge_owner (i : Fin 4) : actualRootEdges u i ∈ (planarCollarMesh u hu hu').complex.faces := by
  apply (simplicialComplexFromBases_mem_faces _ (collarBasis_inter u hu hu') _).mpr
  refine ⟨by simp [actualRootEdges],collarEdgeOwner i,?_⟩
  fin_cases i
  · exact two_vertices_subset (collarBasis u hu hu' 2) 2 1
  · exact two_vertices_subset (collarBasis u hu hu' 4) 2 1
  · exact two_vertices_subset (collarBasis u hu hu' 0) 0 2
  · exact two_vertices_subset (collarBasis u hu hu' 0) 2 1

variable (α η ζ ε : ℝ) (hsg : FullSigns α u η ζ ε)
variable (hr : 0<ratioCentral ε ∧ 0<ratioReceiver α u η ζ ε ∧ ratioCentral ε+ratioReceiver α u η ζ ε<1)

theorem planar_collar_trace_match :
    traceFaceSets (planarCollarMesh u hu hu') (frontier (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2)))=
    traceFaceSets (ordinaryCapMesh u hu (by linarith) α η ζ ε hsg hr)
      (frontier (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2))) :=
  traceFaceSets_eq_of_common_cover _ _ _ (actualRootEdges u)
    (collarEdge_owner u hu hu') (ordinaryEdge_owner u hu (by linarith) α η ζ ε hsg hr)
    (ordinary_frontier_cover u hu (by linarith))

include hsg hr in
/-- The four literal edges are exactly the whole actual parent boundary.
For the reverse inclusion they occur in both meshes, so the collar
avoidance theorem prevents a point of the edge from being interior. -/
theorem ordinary_frontier_eq_edges : frontier (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2))=
    ⋃ i : Fin 4,convexHull ℝ (actualRootEdges u i:Set (E 2)) := by
  apply Subset.antisymm (ordinary_frontier_cover u hu (by linarith))
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  have hp:x∈basisUnion (ordinaryBasis u hu (by linarith)):=by
    have hs:=ordinaryEdge_owner u hu (by linarith) α η ζ ε hsg hr i
    obtain ⟨_,j,hj⟩:=(simplicialComplexFromBases_mem_faces _ (ordinaryBasis_inter u hu (by linarith) α η ζ ε hsg hr) _).mp hs
    exact mem_iUnion.mpr ⟨j,convexHull_mono hj hi⟩
  have hc:x∈basisUnion (collarBasis u hu hu'):=by
    have hs:=collarEdge_owner u hu hu' i
    obtain ⟨_,j,hj⟩:=(simplicialComplexFromBases_mem_faces _ (collarBasis_inter u hu hu') _).mp hs
    exact mem_iUnion.mpr ⟨j,convexHull_mono hj hi⟩
  rw [frontier,show closure (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2))=basisUnion (ordinaryBasis u hu (by linarith)) from basisUnion_regular _]
  exact ⟨hp,fun h=>Set.disjoint_left.mp (parent_avoids_closed_collar u hu hu')
    (show x∈interior (basisUnion (ordinaryBasis u hu (by linarith))) from interior_subset h) hc⟩

end RitzPk.PlanarGeometry
