import RitzPk.Seeds.PlanarClearance
import RitzPk.Geometry.TraceBoundaryCover

/-! The ordinary cap is the literal TWO-triangle parent. Common root
and child trace faces follow from the four complete edges, the actual
frontier cover, and the trusted centroid face test. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace RitzPk.PlanarGeometry
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open scoped Classical

variable (u : ℝ) (hu : 0<u) (hu' : u<1)

def ordinaryBasis (i : Fin 2) : AffineBasis (Fin 3) ℝ (E 2) := by
  let p := fun j => pairPlane (parent u (parentCapFaces i j))
  have hp : 0<Ritz71.planarDet (p 0) (p 1) (p 2) := by
    fin_cases i
    · change 0<Ritz71.planarDet (pairPlane (parent u 0)) (pairPlane (parent u 1)) (pairPlane (parent u 3))
      rw [pairPlane_det,(parent_cap_dets u).1]
      exact div_pos (mul_pos (mul_pos (by norm_num) hu) (sub_pos.mpr hu')) (by norm_num)
    · change 0<Ritz71.planarDet (pairPlane (parent u 1)) (pairPlane (parent u 2)) (pairPlane (parent u 3))
      rw [pairPlane_det,(parent_cap_dets u).2]; positivity
  have hi := Ritz71.affineIndependent_of_planarDet p hp.ne'
  exact ⟨p,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

theorem triple_range {X : Type*} (f : Fin 3 → X) : range f = {f 0,f 1,f 2} := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

theorem pairPlane_hull (S : Set Point) :
    pairPlane '' convexHull ℝ S = convexHull ℝ (pairPlane '' S) :=
  pairPlane.toAffineMap.image_convexHull _

theorem ordinaryBasis_cover : basisUnion (ordinaryBasis u hu hu')=pairPlane '' parentBody u := by
  rw [basisUnion,iUnion_fin_two,parentBody,Set.image_union]
  simp only [basisHull, triangle, pairPlane_hull, Set.image_insert_eq, Set.image_singleton]
  rw [triple_range (ordinaryBasis u hu hu' 0), triple_range (ordinaryBasis u hu hu' 1)]
  rfl

variable (α η ζ ε : ℝ) (hsg : FullSigns α u η ζ ε)
variable (hr : 0<ratioCentral ε ∧ 0<ratioReceiver α u η ζ ε ∧ ratioCentral ε+ratioReceiver α u η ζ ε<1)

theorem ordinary_vertex_image (c i : Fin 2) (j : Fin 3) :
    (planarChild α u η ζ ε hr c).apply (ordinaryBasis u hu hu' i j)=childCapBasis α u η ζ ε hsg c i j := by
  revert c
  rw [Fin.forall_fin_two]
  constructor
  · change (planarChild α u η ζ ε hr 0).apply (pairPlane (parent u (parentCapFaces i j))) = _
    rw [planarChild_zero,centralSimilarity_vertex]
    fin_cases i <;> fin_cases j <;> rfl
  · change (planarChild α u η ζ ε hr 1).apply (pairPlane (parent u (parentCapFaces i j))) = _
    rw [planarChild_one,receiverSimilarity_vertex]
    fin_cases i <;> fin_cases j <;> rfl

theorem ordinary_range_image (c i : Fin 2) :
    (planarChild α u η ζ ε hr c).apply '' range (ordinaryBasis u hu hu' i)=range (childCapBasis α u η ζ ε hsg c i) := by
  rw [← Set.range_comp]
  congr 1
  funext j
  exact ordinary_vertex_image u hu hu' α η ζ ε hsg hr c i j

include hsg hr in
theorem ordinaryBasis_inter (i j : Fin 2) :
    basisHull (ordinaryBasis u hu hu') i ∩ basisHull (ordinaryBasis u hu hu') j =
      convexHull ℝ (range (ordinaryBasis u hu hu' i) ∩ range (ordinaryBasis u hu hu' j)) := by
  let F:=planarChild α u η ζ ε hr 0
  have hI : ∀ a : Fin 2, F.apply '' range (ordinaryBasis u hu hu' a)=range (childCapBasis α u η ζ ε hsg 0 a) :=
    ordinary_range_image u hu hu' α η ζ ε hsg hr 0
  have hF (S : Set (E 2)) : F.apply '' convexHull ℝ S = convexHull ℝ (F.apply '' S) :=
    F.affineMap.image_convexHull _
  have hH : ∀ a : Fin 2, F.apply '' basisHull (ordinaryBasis u hu hu') a=basisHull (childCapBasis α u η ζ ε hsg 0) a := by
    intro a; unfold basisHull; rw [hF,hI]
  have he : F.apply '' (basisHull (ordinaryBasis u hu hu') i ∩ basisHull (ordinaryBasis u hu hu') j)=
      F.apply '' convexHull ℝ (range (ordinaryBasis u hu hu' i) ∩ range (ordinaryBasis u hu hu' j)) := by
    rw [Set.image_inter F.injective,hH,hH,childCapBasis_inter,← hI,← hI,
      ← Set.image_inter F.injective,hF]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨y,hy,heq⟩ := he ▸ (show F.apply x∈F.apply '' (basisHull (ordinaryBasis u hu hu') i ∩ basisHull (ordinaryBasis u hu hu') j) from ⟨x,hx,rfl⟩)
    exact (F.injective heq) ▸ hy
  · intro x hx
    obtain ⟨y,hy,heq⟩ := he.symm ▸ (show F.apply x∈F.apply '' convexHull ℝ (range (ordinaryBasis u hu hu' i) ∩ range (ordinaryBasis u hu hu' j)) from ⟨x,hx,rfl⟩)
    exact (F.injective heq) ▸ hy

def ordinaryCapMesh : BoundaryFittedMesh (basisUnionOpen (ordinaryBasis u hu hu')) :=
  basisUnionMesh _ (ordinaryBasis_inter u hu hu' α η ζ ε hsg hr)

def actualRootEdges (i : Fin 4) : Finset (E 2) := {pairPlane (parent u i),pairPlane (parent u (i+1))}

theorem actualRootEdges_hull (i : Fin 4) :
    convexHull ℝ (actualRootEdges u i : Set (E 2))=pairPlane '' edgeHull (parent u i) (parent u (i+1)) := by
  rw [edgeHull,pairPlane_hull]; congr 1
  simp [actualRootEdges,Set.image_insert_eq,Set.image_singleton]

/-- Only the inclusion is needed: the centroid test filters the same
actual whole frontier in both meshes, without assuming every candidate
edge is a boundary face. -/
theorem ordinary_frontier_cover : (frontier (basisUnionOpen (ordinaryBasis u hu hu') : Set (E 2))) ⊆
    ⋃ i,convexHull ℝ (actualRootEdges u i : Set (E 2)) := by
  intro x hx
  have hxbody := frontier_subset_closure hx
  rw [show closure (basisUnionOpen (ordinaryBasis u hu hu') : Set (E 2))=basisUnion (ordinaryBasis u hu hu') from basisUnion_regular _,ordinaryBasis_cover u hu hu'] at hxbody
  obtain ⟨y,hy,rfl⟩:=hxbody
  by_contra hn
  have havoid (i : Fin 4) : y∉edgeHull (parent u i) (parent u (i+1)) := by
    intro h; apply hn; exact mem_iUnion.mpr ⟨i,by rw [actualRootEdges_hull]; exact ⟨y,h,rfl⟩⟩
  have h₀ : 0<orient (parent u 1) (parent u 3) (parent u 0) := by
    rw [orient_cyclic (parent u 0) (parent u 1) (parent u 3),(parent_cap_dets u).1]
    exact div_pos (mul_pos (mul_pos (by norm_num) hu) (sub_pos.mpr hu')) (by norm_num)
  have h₁ : 0<orient (parent u 3) (parent u 1) (parent u 2) := by
    rw [← orient_cyclic (parent u 3) (parent u 1) (parent u 2),(parent_cap_dets u).2]; positivity
  have hP : parentBody u=triangle (parent u 1) (parent u 3) (parent u 0)∪triangle (parent u 3) (parent u 1) (parent u 2) := by
    unfold parentBody
    rw [triangle_cyclic (parent u 0) (parent u 1) (parent u 3),triangle_cyclic (parent u 3) (parent u 1) (parent u 2)]
  have hy' : y∈interior (parentBody u) := by
    rw [hP] at hy ⊢
    exact two_triangles_interior_of_away h₀ h₁ hy (havoid 3) (havoid 0) (havoid 1) (havoid 2)
  have hint : pairPlane y∈(basisUnionOpen (ordinaryBasis u hu hu') : Set (E 2)) := by
    change pairPlane y∈interior (basisUnion (ordinaryBasis u hu hu'))
    rw [ordinaryBasis_cover u hu hu']
    change pairPlaneHomeomorph y ∈ interior (pairPlaneHomeomorph '' parentBody u)
    rw [← pairPlaneHomeomorph.image_interior]
    exact ⟨y,hy',rfl⟩
  have hxnot := hx.2
  rw [(basisUnionOpen (ordinaryBasis u hu hu')).isOpen.interior_eq] at hxnot
  exact hxnot hint

/-- Finite edge ownership, before physical coordinates are substituted. -/
def ordinaryEdgeOwner : Fin 4 → Fin 2 := ![0,1,1,0]
def childEdgeOwner : Fin 2 → Fin 4 → Fin 18 := ![![1,3,7,9],![15,14,12,16]]

theorem two_vertices_subset (f : Fin 3 → E 2) (j k : Fin 3) :
    (↑({f j,f k} : Finset (E 2)) : Set (E 2)) ⊆ range f := by
  intro x hx
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨j,rfl⟩
  · exact ⟨k,rfl⟩

theorem ordinaryEdge_owner (i : Fin 4) :
    actualRootEdges u i ∈ (ordinaryCapMesh u hu hu' α η ζ ε hsg hr).complex.faces := by
  apply (simplicialComplexFromBases_mem_faces _ (ordinaryBasis_inter u hu hu' α η ζ ε hsg hr) _).mpr
  refine ⟨by simp [actualRootEdges],ordinaryEdgeOwner i,?_⟩
  fin_cases i
  · exact two_vertices_subset (ordinaryBasis u hu hu' 0) 0 1
  · exact two_vertices_subset (ordinaryBasis u hu hu' 1) 0 1
  · exact two_vertices_subset (ordinaryBasis u hu hu' 1) 1 2
  · exact two_vertices_subset (ordinaryBasis u hu hu' 0) 2 0

theorem rootEdge_frame_owner (i : Fin 4) :
    actualRootEdges u i ∈ (actualPlanarFrameMesh α u η ζ ε hsg).complex.faces := by
  apply (simplicialComplexFromBases_mem_faces _ (frameBasis_inter α u η ζ ε hsg) _).mpr
  refine ⟨by simp [actualRootEdges],⟨(rootEdgeCell i).val,by fin_cases i <;> decide⟩,?_⟩
  fin_cases i
  · exact two_vertices_subset (frameBasis α u η ζ ε hsg 0) 0 1
  · exact two_vertices_subset (frameBasis α u η ζ ε hsg 2) 0 1
  · exact two_vertices_subset (frameBasis α u η ζ ε hsg 5) 0 1
  · exact two_vertices_subset (frameBasis α u η ζ ε hsg 8) 0 1

theorem childEdge_frame_owner (c : Fin 2) (i : Fin 4) :
    (actualRootEdges u i).image (planarChild α u η ζ ε hr c).affineMap ∈ (actualPlanarFrameMesh α u η ζ ε hsg).complex.faces := by
  apply (simplicialComplexFromBases_mem_faces _ (frameBasis_inter α u η ζ ε hsg) _).mpr
  refine ⟨(by simp [actualRootEdges]),childEdgeOwner c i,?_⟩
  simp only [actualRootEdges,Finset.image_insert,Finset.image_singleton,ChildSimilarity.affineMap_apply]
  revert c
  rw [Fin.forall_fin_two]
  constructor
  · simp only [planarChild_zero,centralSimilarity_vertex]
    fin_cases i
    · exact two_vertices_subset (frameBasis α u η ζ ε hsg 1) 2 1
    · exact two_vertices_subset (frameBasis α u η ζ ε hsg 3) 1 0
    · exact two_vertices_subset (frameBasis α u η ζ ε hsg 7) 2 1
    · exact two_vertices_subset (frameBasis α u η ζ ε hsg 9) 2 1
  · simp only [planarChild_one,receiverSimilarity_vertex]
    fin_cases i
    · exact two_vertices_subset (frameBasis α u η ζ ε hsg 15) 0 2
    · exact two_vertices_subset (frameBasis α u η ζ ε hsg 14) 2 1
    · exact two_vertices_subset (frameBasis α u η ζ ε hsg 12) 2 1
    · exact two_vertices_subset (frameBasis α u η ζ ε hsg 16) 2 1

theorem planar_root_trace_match :
    traceFaceSets (actualPlanarFrameMesh α u η ζ ε hsg) (frontier (basisUnionOpen (ordinaryBasis u hu hu') : Set (E 2))) =
    traceFaceSets (ordinaryCapMesh u hu hu' α η ζ ε hsg hr) (frontier (basisUnionOpen (ordinaryBasis u hu hu') : Set (E 2))) :=
  traceFaceSets_eq_of_common_cover _ _ _ (actualRootEdges u)
    (rootEdge_frame_owner u α η ζ ε hsg) (ordinaryEdge_owner u hu hu' α η ζ ε hsg hr)
    (ordinary_frontier_cover u hu hu')

theorem planar_child_trace_match (c : Fin 2) :
    traceFaceSets (actualPlanarFrameMesh α u η ζ ε hsg)
        ((planarChild α u η ζ ε hr c).apply '' frontier (basisUnionOpen (ordinaryBasis u hu hu') : Set (E 2))) =
      traceFaceSets ((planarChild α u η ζ ε hr c).meshImage (ordinaryCapMesh u hu hu' α η ζ ε hsg hr))
        ((planarChild α u η ζ ε hr c).apply '' frontier (basisUnionOpen (ordinaryBasis u hu hu') : Set (E 2))) := by
  let F:=planarChild α u η ζ ε hr c
  let D : DecidableEq (E 2) := inferInstance
  letI : DecidableEq (E 2) := fun a b => Classical.propDecidable (a = b)
  apply traceFaceSets_eq_of_common_cover _ _ _ (fun i => (actualRootEdges u i).image F.affineMap)
  · intro i
    have he : (actualRootEdges u i).image F.affineMap =
        @Finset.image (E 2) (E 2) D
          F.affineMap (actualRootEdges u i) := by ext; simp
    rw [he]
    exact childEdge_frame_owner u α η ζ ε hsg hr c i
  · intro i; exact RitzMain.Geometry.simplicialComplexAffineImage_image_face
      (ordinaryCapMesh u hu hu' α η ζ ε hsg hr).complex F.affineMap F.injective (ordinaryEdge_owner u hu hu' α η ζ ε hsg hr i)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩:=mem_iUnion.mp (ordinary_frontier_cover u hu hu' hx)
    refine mem_iUnion.mpr ⟨i,?_⟩
    rw [RitzMain.Geometry.convexHull_finset_affineImage]
    exact ⟨x,hi,rfl⟩

/-- The actual root open domain is unchanged when using the ordinary
cap instead of the filled refinement. -/
theorem ordinary_open_eq_filled
    (hcov : parentBody u=(⋃ i:Fin 18,frameHull α u η ζ ε i)∪centralCapBody α u η ε∪placedReceiverCapBody α u η ζ ε) :
    (basisUnionOpen (ordinaryBasis u hu hu') : Set (E 2)) =
      (basisUnionOpen (fullFilledBasis α u η ζ ε hsg) : Set (E 2)) := by
  change interior (basisUnion (ordinaryBasis u hu hu'))=interior (basisUnion (fullFilledBasis α u η ζ ε hsg))
  rw [ordinaryBasis_cover u hu hu',filledBasis_actual_parent α u η ζ ε hsg hcov]

/-- Exactly the child trace contract of PhysicalFrameGeometry. -/
theorem planar_child_trace_contract (c : Fin 2) :
    traceFaceSets (actualPlanarFrameMesh α u η ζ ε hsg)
        ((planarChild α u η ζ ε hr c).apply '' frontier (basisUnionOpen (ordinaryBasis u hu hu') : Set (E 2))) =
      (fun S => (planarChild α u η ζ ε hr c).apply '' S) ''
        traceFaceSets (ordinaryCapMesh u hu hu' α η ζ ε hsg hr)
          (frontier (basisUnionOpen (ordinaryBasis u hu hu') : Set (E 2))) := by
  rw [planar_child_trace_match u hu hu' α η ζ ε hsg hr c,ChildSimilarity.traceFaceSets_image]

end RitzPk.PlanarGeometry
