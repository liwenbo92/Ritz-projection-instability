import RitzPk.Seeds.PlanarCollarCertificate
import RitzPk.Seeds.PlanarBoundaryMatching

/-! Actual enclosing triangle and collar of the planar nonconvex root.
The three extreme parent vertices form a convex triangle. The unused
corner is filled by one triangle, and a six-triangle radial annulus
joins it to the enclosing simplex. The ordinary two-cell cap stays
unchanged. No extra vertex is inserted on any root edge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace RitzPk.PlanarGeometry
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open scoped Classical

variable (u : ℝ) (hu : 0<u) (hu' : u<1/8)

def enclosureVertex (i : Fin 7) : E 2 := pairPlane (collarVertex u i)

include hu hu' in
theorem enclosureVertex_injective : Function.Injective (enclosureVertex u) :=
  pairPlane_injective.comp (collarVertex_injective u hu hu')

def enclosureCellBasis (i : Fin 9) : AffineBasis (Fin 3) ℝ (E 2) := by
  let v := enclosureVertex u ∘ collarFaces i
  have hp : 0<Ritz71.planarDet (v 0) (v 1) (v 2) := by
    simp only [v,Function.comp_apply,enclosureVertex,pairPlane_det]
    exact realizesSign_pos (collar_realizes_code u hu hu' _ _ _) (collar_faces_positive_code i)
  have hi:=Ritz71.affineIndependent_of_planarDet v hp.ne'
  exact ⟨v,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

theorem enclosureCell_range (i : Fin 9) :
    range (enclosureCellBasis u hu hu' i)=enclosureVertex u '' (collarLabels i : Set (Fin 7)) := by
  change range (enclosureVertex u ∘ collarFaces i) = _
  ext x
  simp [collarLabels]

theorem enclosureCell_hull (i : Fin 9) :
    basisHull (enclosureCellBasis u hu hu') i=pairPlane '' indexedLabelHull (collarVertex u) (collarLabels i) := by
  rw [basisHull,enclosureCell_range,indexedLabelHull]
  change convexHull ℝ ((pairPlane ∘ collarVertex u) '' (collarLabels i : Set (Fin 7)))=_
  rw [Set.image_comp]
  exact (pairPlane.toAffineMap.image_convexHull _).symm

theorem enclosureCell_inter (i j : Fin 9) :
    basisHull (enclosureCellBasis u hu hu') i ∩ basisHull (enclosureCellBasis u hu hu') j=
      convexHull ℝ (range (enclosureCellBasis u hu hu' i)∩range (enclosureCellBasis u hu hu' j)) := by
  rw [enclosureCell_hull,enclosureCell_hull,← Set.image_inter pairPlane_injective,
    collar_hulls_inter u hu hu' i j,enclosureCell_range,enclosureCell_range,
    ← Set.image_inter (enclosureVertex_injective u hu hu'),← Finset.coe_inter,indexedLabelHull]
  change pairPlane '' convexHull ℝ (collarVertex u '' (↑(collarLabels i∩collarLabels j) : Set (Fin 7))) =
    convexHull ℝ ((pairPlane ∘ collarVertex u) '' (↑(collarLabels i∩collarLabels j) : Set (Fin 7)))
  rw [Set.image_comp]
  exact pairPlane.toAffineMap.image_convexHull _

def collarIndex (i : Fin 7) : Fin 9 := ⟨i.val+2,by omega⟩
def collarBasis (i : Fin 7) : AffineBasis (Fin 3) ℝ (E 2) := enclosureCellBasis u hu hu' (collarIndex i)

theorem collarBasis_inter (i j : Fin 7) :
    basisHull (collarBasis u hu hu') i ∩ basisHull (collarBasis u hu hu') j=
      convexHull ℝ (range (collarBasis u hu hu' i) ∩ range (collarBasis u hu hu' j)) :=
  enclosureCell_inter u hu hu' _ _

def planarCollarMesh : BoundaryFittedMesh (basisUnionOpen (collarBasis u hu hu')) :=
  basisUnionMesh _ (collarBasis_inter u hu hu')

def enclosingBasis : AffineBasis (Fin 3) ℝ (E 2) := by
  let v : Fin 3 → E 2 := fun i=>enclosureVertex u ⟨i.val+4,by omega⟩
  have hp : 0<Ritz71.planarDet (v 0) (v 1) (v 2) := by
    change 0<Ritz71.planarDet (pairPlane (collarVertex u 4)) (pairPlane (collarVertex u 5)) (pairPlane (collarVertex u 6))
    rw [pairPlane_det]
    exact realizesSign_pos (collar_realizes_code u hu hu' 4 5 6) (by decide)
  have hi:=Ritz71.affineIndependent_of_planarDet v hp.ne'
  exact ⟨v,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

def enclosingOpen : TopologicalSpace.Opens (E 2) :=
  ⟨interior (convexHull ℝ (range (enclosingBasis u hu hu'))),isOpen_interior⟩

theorem enclosingHull_eq : convexHull ℝ (range (enclosingBasis u hu hu')) =
    pairPlane '' triangle (collarVertex u 4) (collarVertex u 5) (collarVertex u 6) := by
  rw [triple_range, triangle, pairPlane_hull]
  simp only [Set.image_insert_eq, Set.image_singleton]
  rfl

include hu in
theorem collar_center_orientations :
    0<orient (parent u 0) (parent u 1) (collarCenter u) ∧
    0<orient (parent u 1) (parent u 2) (collarCenter u) ∧
    0<orient (parent u 2) (parent u 0) (collarCenter u) ∧
    0<orient (collarVertex u 4) (collarVertex u 5) (collarCenter u) ∧
    0<orient (collarVertex u 5) (collarVertex u 6) (collarCenter u) ∧
    0<orient (collarVertex u 6) (collarVertex u 4) (collarCenter u) := by
  have h4 : collarVertex u 4 = 4 • parent u 0 - 3 • collarCenter u := rfl
  have h5 : collarVertex u 5 = 4 • parent u 1 - 3 • collarCenter u := rfl
  have h6 : collarVertex u 6 = 4 • parent u 2 - 3 • collarCenter u := rfl
  rw [h4,h5,h6]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [collarCenter,parent_coord0,parent_coord1,parent_coord2,s,orient,det,
      smul_eq_mul,nsmul_eq_mul] <;> ring_nf <;> linarith

include hu hu' in
theorem collar_inner_stellar : triangle (parent u 0) (parent u 1) (parent u 2)=
    parentBody u∪triangle (parent u 2) (parent u 0) (parent u 3) := by
  have h₀ : 0<orient (parent u 0) (parent u 1) (parent u 2) := by
    simp only [parent_coord0,parent_coord1,parent_coord2,s,orient,det,Prod.fst_sub,Prod.snd_sub]
    linarith
  have h₁ : 0<orient (parent u 0) (parent u 1) (parent u 3) := by
    rw [(parent_cap_dets u).1]; nlinarith [mul_pos hu (show 0<1-u by linarith)]
  have h₂ : 0<orient (parent u 1) (parent u 2) (parent u 3) := by
    rw [(parent_cap_dets u).2]; positivity
  have h₃ : 0<orient (parent u 2) (parent u 0) (parent u 3) := by
    exact realizesSign_pos (collar_realizes_code u hu hu' 2 0 3) (by decide)
  simpa only [parentBody] using triangle_stellar_cover _ _ _ _ h₀ h₁ h₂ h₃

/-- Exact two-triangle annulus piece on each side of the convex triangle. -/
theorem collar_wedge (i : Fin 3) :
    triangle (collarCenter u) (collarVertex u ⟨i.val+4,by omega⟩)
      (collarVertex u ⟨(i+1).val+4,by omega⟩) =
    triangle (collarVertex u ⟨i.val+4,by omega⟩) (collarVertex u ⟨(i+1).val+4,by omega⟩)
      (parent u ⟨i.val,by omega⟩) ∪
    triangle (collarVertex u ⟨(i+1).val+4,by omega⟩) (parent u ⟨(i+1).val,by omega⟩) (parent u ⟨i.val,by omega⟩) ∪
    triangle (collarCenter u) (parent u ⟨i.val,by omega⟩) (parent u ⟨(i+1).val,by omega⟩) := by
  have h := radial_wedge_cover (collarCenter u) (collarVertex u ⟨i.val+4,by omega⟩)
    (collarVertex u ⟨(i+1).val+4,by omega⟩) (3/4:ℝ) (by norm_num) (by norm_num)
  have he (j : Fin 3) : AffineMap.lineMap (collarCenter u) (collarVertex u ⟨j.val+4,by omega⟩) (1-(3/4:ℝ))=
      parent u ⟨j.val,by omega⟩ := by
    have hid (P O : Point) : AffineMap.lineMap O (4 • P - 3 • O) (1-(3/4:ℝ))=P := by
      apply Prod.ext <;> norm_num [AffineMap.lineMap_apply,smul_eq_mul,nsmul_eq_mul] <;> ring
    fin_cases j
    · exact hid (parent u 0) (collarCenter u)
    · exact hid (parent u 1) (collarCenter u)
    · exact hid (parent u 2) (collarCenter u)
  dsimp only at h
  rw [he i,he (i+1)] at h
  exact h

def enclosureHullPoint (i : Fin 9) : Set Point :=
  triangle (collarVertex u (collarFaces i 0)) (collarVertex u (collarFaces i 1)) (collarVertex u (collarFaces i 2))

theorem enclosureCell_hull_point (i : Fin 9) :
    basisHull (enclosureCellBasis u hu hu') i=pairPlane '' enclosureHullPoint u i := by
  rw [basisHull, triple_range, enclosureHullPoint, triangle, pairPlane_hull]
  simp only [Set.image_insert_eq, Set.image_singleton]
  rfl

include hu hu' in
/-- Closed coverage by the actual nine triangles. The old cap is two of
these cells; the collar is the remaining seven. -/
theorem enclosure_cover_point :
    triangle (collarVertex u 4) (collarVertex u 5) (collarVertex u 6)=⋃ i : Fin 9,enclosureHullPoint u i := by
  obtain ⟨h0,h1,h2,h4,h5,h6⟩:=collar_center_orientations u hu
  have ho : 0<orient (collarVertex u 4) (collarVertex u 5) (collarVertex u 6) :=
    realizesSign_pos (collar_realizes_code u hu hu' 4 5 6) (by decide)
  have hi : 0<orient (parent u 0) (parent u 1) (parent u 2) := by
    simp only [parent_coord0,parent_coord1,parent_coord2,s,orient,det,Prod.fst_sub,Prod.snd_sub]
    linarith
  have hinner := triangle_stellar_cover _ _ _ _ hi h0 h1 h2
  have houter := triangle_stellar_cover _ _ _ _ ho h4 h5 h6
  rw [triangle_cyclic (collarCenter u) (collarVertex u 4) (collarVertex u 5),
    triangle_cyclic (collarCenter u) (collarVertex u 5) (collarVertex u 6),
    triangle_cyclic (collarCenter u) (collarVertex u 6) (collarVertex u 4)] at houter
  rw [triangle_cyclic (collarCenter u) (parent u 0) (parent u 1),
    triangle_cyclic (collarCenter u) (parent u 1) (parent u 2),
    triangle_cyclic (collarCenter u) (parent u 2) (parent u 0)] at hinner
  have hw0 := collar_wedge u 0
  have hw1 := collar_wedge u 1
  have hw2 := collar_wedge u 2
  let T := enclosureHullPoint u
  have e0 : triangle (collarCenter u) (collarVertex u 4) (collarVertex u 5) =
      T 3 ∪ T 4 ∪ triangle (collarCenter u) (parent u 0) (parent u 1) := hw0
  have e1 : triangle (collarCenter u) (collarVertex u 5) (collarVertex u 6) =
      T 5 ∪ T 6 ∪ triangle (collarCenter u) (parent u 1) (parent u 2) := hw1
  have e2 : triangle (collarCenter u) (collarVertex u 6) (collarVertex u 4) =
      T 7 ∪ T 8 ∪ triangle (collarCenter u) (parent u 2) (parent u 0) := hw2
  have hcap : triangle (parent u 0) (parent u 1) (parent u 2) = T 0 ∪ T 1 ∪ T 2 :=
    collar_inner_stellar u hu hu'
  calc
    _ = (T 3 ∪ T 4 ∪ triangle (collarCenter u) (parent u 0) (parent u 1)) ∪
        (T 5 ∪ T 6 ∪ triangle (collarCenter u) (parent u 1) (parent u 2)) ∪
        (T 7 ∪ T 8 ∪ triangle (collarCenter u) (parent u 2) (parent u 0)) := by
          rw [houter,e0,e1,e2]
    _ = (triangle (collarCenter u) (parent u 0) (parent u 1) ∪
        triangle (collarCenter u) (parent u 1) (parent u 2) ∪
        triangle (collarCenter u) (parent u 2) (parent u 0)) ∪
        (T 3 ∪ T 4 ∪ T 5 ∪ T 6 ∪ T 7 ∪ T 8) := by ac_rfl
    _ = (T 0 ∪ T 1 ∪ T 2) ∪ (T 3 ∪ T 4 ∪ T 5 ∪ T 6 ∪ T 7 ∪ T 8) := by rw [← hinner,hcap]
    _ = ⋃ i : Fin 9,T i := by
      ext x
      simp [Fin.exists_fin_succ, or_assoc] <;> rfl

theorem enclosure_cover : convexHull ℝ (range (enclosingBasis u hu hu'))=basisUnion (enclosureCellBasis u hu hu') := by
  rw [enclosingHull_eq,enclosure_cover_point u hu hu',Set.image_iUnion,basisUnion]
  exact iUnion_congr fun i => (enclosureCell_hull_point u hu hu' i).symm

theorem enclosure_old_cap :
    basisUnion (enclosureCellBasis u hu hu')=
      basisUnion (ordinaryBasis u hu (by linarith)) ∪ basisUnion (collarBasis u hu hu') := by
  ext x; constructor
  · intro hx; obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    by_cases h:i.val<2
    · left; refine mem_iUnion.mpr ⟨⟨i.val,h⟩,?_⟩
      have e : basisHull (ordinaryBasis u hu (by linarith)) ⟨i.val,h⟩=basisHull (enclosureCellBasis u hu hu') i := by
        have hi' : i=0 ∨ i=1 := by omega
        rcases hi' with rfl|rfl <;> rw [basisHull,basisHull,triple_range,triple_range] <;> rfl
      rwa [e]
    · right; refine mem_iUnion.mpr ⟨⟨i.val-2,by omega⟩,?_⟩
      change x∈basisHull (enclosureCellBasis u hu hu') (collarIndex ⟨i.val-2,by omega⟩)
      rw [show collarIndex ⟨i.val-2,by omega⟩ = i by apply Fin.ext; simp [collarIndex]; omega]
      exact hi
  · rintro (hx|hx)
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨⟨i.val,by omega⟩,?_⟩
      fin_cases i <;> rw [basisHull,triple_range] at hi ⊢ <;> exact hi
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨collarIndex i,hi⟩

end RitzPk.PlanarGeometry
