import RitzPk.Seeds.PlanarFilledCoverage
import RitzPk.Seeds.PlanarFullIntersections
import RitzPk.Geometry.RegularBasisUnion
import RitzPk.Seeds.PlanarFacetGraph

/-! The actual filled planar parent and its three subfamilies. Closed
hull intersections are supplied by the cofinal sparse sign certificate.
The ordinary cap geometry remains the literal two triangles. No extra
vertex is inserted into any root or child edge. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace RitzPk.PlanarGeometry
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open scoped Classical

variable (α u η ζ ε : ℝ) (hsg : FullSigns α u η ζ ε)

def euclideanFullVertex (i : Fin 14) : E 2 := pairPlane (frameVertices α u η ζ ε i)

include hsg in
theorem euclideanFullVertex_injective : Function.Injective (euclideanFullVertex α u η ζ ε) :=
  pairPlane_injective.comp (fullVertices_injective α u η ζ ε hsg)

/-- The entire 22-cell family, with strictly positive physical area. -/
def fullFilledBasis (i : Fin 22) : AffineBasis (Fin 3) ℝ (E 2) := by
  let p := euclideanFullVertex α u η ζ ε ∘ fullFilledFaces i
  have hp : 0<Ritz71.planarDet (p 0) (p 1) (p 2) := by
    simp only [p,Function.comp_apply,euclideanFullVertex,pairPlane_det]
    have h := fullFaces_positive_code i
    exact realizesSign_pos (full_realizes_code α u η ζ ε hsg _ _ _ (by rw [h]; decide)) h
  have hi := Ritz71.affineIndependent_of_planarDet p hp.ne'
  exact ⟨p,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

theorem fullFilledBasis_range (i : Fin 22) :
    range (fullFilledBasis α u η ζ ε hsg i) =
      euclideanFullVertex α u η ζ ε '' (fullLabels i : Set (Fin 14)) := by
  change range (euclideanFullVertex α u η ζ ε ∘ fullFilledFaces i) = _
  ext x
  simp [fullLabels]

theorem fullFilledBasis_hull (i : Fin 22) :
    basisHull (fullFilledBasis α u η ζ ε hsg) i =
      pairPlane '' fullLabeledHull (frameVertices α u η ζ ε) (fullLabels i) := by
  rw [basisHull,fullFilledBasis_range,fullLabeledHull]
  change convexHull ℝ ((pairPlane ∘ frameVertices α u η ζ ε) '' (fullLabels i : Set (Fin 14))) = _
  rw [Set.image_comp]
  exact (pairPlane.toAffineMap.image_convexHull _).symm

theorem fullFilledBasis_inter (i j : Fin 22) :
    basisHull (fullFilledBasis α u η ζ ε hsg) i ∩ basisHull (fullFilledBasis α u η ζ ε hsg) j =
      convexHull ℝ (range (fullFilledBasis α u η ζ ε hsg i) ∩ range (fullFilledBasis α u η ζ ε hsg j)) := by
  rw [fullFilledBasis_hull,fullFilledBasis_hull,← Set.image_inter pairPlane_injective,
    full_filled_hulls_inter α u η ζ ε hsg i j,fullFilledBasis_range,fullFilledBasis_range,
    ← Set.image_inter (euclideanFullVertex_injective α u η ζ ε hsg),← Finset.coe_inter]
  unfold fullLabeledHull
  change pairPlane '' convexHull ℝ (frameVertices α u η ζ ε '' (↑(fullLabels i∩fullLabels j) : Set (Fin 14))) =
    convexHull ℝ ((pairPlane ∘ frameVertices α u η ζ ε) '' (↑(fullLabels i∩fullLabels j) : Set (Fin 14)))
  rw [Set.image_comp]
  exact pairPlane.toAffineMap.image_convexHull _

def frameIndex (i : Fin 18) : Fin 22 := ⟨i.val,by omega⟩
def capIndex (c : Fin 2) (i : Fin 2) : Fin 22 := ⟨18+2*c.val+i.val,by omega⟩

def frameBasis (i : Fin 18) : AffineBasis (Fin 3) ℝ (E 2) := fullFilledBasis α u η ζ ε hsg (frameIndex i)
def childCapBasis (c : Fin 2) (i : Fin 2) : AffineBasis (Fin 3) ℝ (E 2) := fullFilledBasis α u η ζ ε hsg (capIndex c i)

theorem frameBasis_inter (i j : Fin 18) : basisHull (frameBasis α u η ζ ε hsg) i ∩ basisHull (frameBasis α u η ζ ε hsg) j =
    convexHull ℝ (range (frameBasis α u η ζ ε hsg i) ∩ range (frameBasis α u η ζ ε hsg j)) :=
  fullFilledBasis_inter α u η ζ ε hsg (frameIndex i) (frameIndex j)

theorem childCapBasis_inter (c : Fin 2) (i j : Fin 2) :
    basisHull (childCapBasis α u η ζ ε hsg c) i ∩ basisHull (childCapBasis α u η ζ ε hsg c) j =
      convexHull ℝ (range (childCapBasis α u η ζ ε hsg c i) ∩ range (childCapBasis α u η ζ ε hsg c j)) :=
  fullFilledBasis_inter α u η ζ ε hsg (capIndex c i) (capIndex c j)

def filledMesh : BoundaryFittedMesh (basisUnionOpen (fullFilledBasis α u η ζ ε hsg)) :=
  basisUnionMesh _ (fullFilledBasis_inter α u η ζ ε hsg)

def actualPlanarFrameMesh : BoundaryFittedMesh (basisUnionOpen (frameBasis α u η ζ ε hsg)) :=
  basisUnionMesh _ (frameBasis_inter α u η ζ ε hsg)

def actualChildCapMesh (c : Fin 2) : BoundaryFittedMesh (basisUnionOpen (childCapBasis α u η ζ ε hsg c)) :=
  basisUnionMesh _ (childCapBasis_inter α u η ζ ε hsg c)

theorem fullLabeledHull_eq_triangle (v : Fin 14 → Point) (i : Fin 22) :
    fullLabeledHull v (fullLabels i) =
      triangle (v (fullFilledFaces i 0)) (v (fullFilledFaces i 1)) (v (fullFilledFaces i 2)) := by
  unfold fullLabeledHull triangle
  congr 1
  ext x
  simp [fullLabels, Fin.exists_fin_succ]
  tauto

/-- Literal equality of subfamily hulls with the earlier source triangles. -/
theorem frameBasis_hull (i : Fin 18) : basisHull (frameBasis α u η ζ ε hsg) i = pairPlane '' frameHull α u η ζ ε i := by
  change basisHull (fullFilledBasis α u η ζ ε hsg) (frameIndex i)=_
  rw [fullFilledBasis_hull, fullLabeledHull_eq_triangle]
  fin_cases i <;> rfl

theorem iUnion_fin_two {X : Type*} (f : Fin 2 → Set X) :
    (⋃ i : Fin 2, f i) = f 0 ∪ f 1 := by
  ext x
  simp only [Set.mem_iUnion,Set.mem_union,Fin.exists_fin_two]

theorem childCapBasis_cover :
    basisUnion (childCapBasis α u η ζ ε hsg 0)=pairPlane '' centralCapBody α u η ε ∧
    basisUnion (childCapBasis α u η ζ ε hsg 1)=pairPlane '' placedReceiverCapBody α u η ζ ε := by
  have h (c i : Fin 2) : basisHull (childCapBasis α u η ζ ε hsg c) i =
      pairPlane '' fullLabeledHull (frameVertices α u η ζ ε) (fullLabels (capIndex c i)) :=
    fullFilledBasis_hull α u η ζ ε hsg (capIndex c i)
  constructor <;>
    rw [basisUnion, iUnion_fin_two, h, h, ← Set.image_union,
      fullLabeledHull_eq_triangle, fullLabeledHull_eq_triangle] <;> rfl

theorem filledBasis_cover_split : basisUnion (fullFilledBasis α u η ζ ε hsg) =
    basisUnion (frameBasis α u η ζ ε hsg) ∪ basisUnion (childCapBasis α u η ζ ε hsg 0) ∪
      basisUnion (childCapBasis α u η ζ ε hsg 1) := by
  ext x; constructor
  · intro hx; obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    by_cases h : i.val<18
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨i.val,h⟩,hi⟩))
    · have hi' : i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 := by omega
      rcases hi' with he|he|he|he
      · have hei : i = capIndex 0 0 := Fin.ext he
        subst i
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨0, hi⟩))
      · have hei : i = capIndex 0 1 := Fin.ext he
        subst i
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨1, hi⟩))
      · have hei : i = capIndex 1 0 := Fin.ext he
        subst i
        exact Or.inr (mem_iUnion.mpr ⟨0, hi⟩)
      · have hei : i = capIndex 1 1 := Fin.ext he
        subst i
        exact Or.inr (mem_iUnion.mpr ⟨1, hi⟩)
  · rintro ((hx|hx)|hx)
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨frameIndex i,hi⟩
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨capIndex 0 i,hi⟩
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨capIndex 1 i,hi⟩

theorem filledBasis_actual_parent
    (hcov : parentBody u=(⋃ i:Fin 18,frameHull α u η ζ ε i)∪centralCapBody α u η ε∪placedReceiverCapBody α u η ζ ε) :
    basisUnion (fullFilledBasis α u η ζ ε hsg)=pairPlane '' parentBody u := by
  rw [filledBasis_cover_split α u η ζ ε hsg,(childCapBasis_cover α u η ζ ε hsg).1,(childCapBasis_cover α u η ζ ε hsg).2,
    basisUnion]; simp_rw [frameBasis_hull α u η ζ ε hsg]
  rw [← Set.image_iUnion,← Set.image_union,← Set.image_union,← hcov]

/-- The caps are disjoint as *closed* sets. Their disjoint labels are
not merely a disjoint-interior or area-zero claim. -/
theorem childCaps_disjoint : Disjoint (basisUnion (childCapBasis α u η ζ ε hsg 0))
    (basisUnion (childCapBasis α u η ζ ε hsg 1)) := by
  rw [Set.disjoint_left]
  rintro x hx hy
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  obtain ⟨j,hj⟩:=mem_iUnion.mp hy
  have hnone : fullLabels (capIndex 0 i)∩fullLabels (capIndex 1 j)=∅ := by fin_cases i <;> fin_cases j <;> decide
  have hi' : x∈basisHull (fullFilledBasis α u η ζ ε hsg) (capIndex 0 i) := hi
  have hj' : x∈basisHull (fullFilledBasis α u η ζ ε hsg) (capIndex 1 j) := hj
  have h := show x∈basisHull (fullFilledBasis α u η ζ ε hsg) (capIndex 0 i) ∩
      basisHull (fullFilledBasis α u η ζ ε hsg) (capIndex 1 j) from ⟨hi',hj'⟩
  rw [fullFilledBasis_hull,fullFilledBasis_hull,← Set.image_inter pairPlane_injective,
    full_filled_hulls_inter α u η ζ ε hsg,hnone] at h
  simpa [fullLabeledHull] using h

end RitzPk.PlanarGeometry
