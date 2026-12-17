import RitzPk.Geometry.RegularBasisUnion
import RitzPk.Geometry.ActualFacetLinks

/-! The finite index family used by an explicit geometric construction
is the actual set of top cells, not just a surjective indexing of them.
Also construct open-union connectedness from actual shared interior
points, and a genuine open complement from two closed subfamilies. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open scoped Classical
variable {d : ℕ} {I : Type*} [Fintype I]
variable (b : I → AffineBasis (Fin (d+1)) ℝ (E d))
variable (hc : ∀ i j, basisHull b i ∩ basisHull b j=convexHull ℝ (range (b i)∩range (b j)))

theorem basisCell_card (a : AffineBasis (Fin (d+1)) ℝ (E d)) :
    (basisCellVertices a).card=d+1 := by
  rw [← Set.ncard_coe_finset, coe_basisCellVertices, Set.ncard_range_of_injective a.ind.injective]
  simp

def basisTopIndex (i : I) : simplicialTopCells (basisUnionMesh b hc).complex :=
  ⟨basisCellVertices (b i),(simplicialComplexFromBases_mem_faces b hc _).mpr
    ⟨basisCellVertices_nonempty _,i,by rw [coe_basisCellVertices]⟩,basisCell_card _⟩

theorem basisTopIndex_surj : Function.Surjective (basisTopIndex b hc) := by
  intro t
  obtain ⟨_,i,hi⟩:=(simplicialComplexFromBases_mem_faces b hc _).mp t.property.1
  have hsub:t.val⊆basisCellVertices (b i):=by
    intro x hx
    change x∈(basisCellVertices (b i):Set (E d))
    rw [coe_basisCellVertices]; exact hi hx
  have he:t.val=basisCellVertices (b i):=Finset.eq_of_subset_of_card_le hsub (by rw [basisCell_card,t.property.2])
  exact ⟨i,Subtype.ext he.symm⟩

def basisTopEquiv (hDistinct : Function.Injective (fun i => range (b i))) :
    I ≃ simplicialTopCells (basisUnionMesh b hc).complex :=
  Equiv.ofBijective (basisTopIndex b hc) ⟨by
    intro i j h
    apply hDistinct
    have he:=congrArg Subtype.val h
    change basisCellVertices (b i)=basisCellVertices (b j) at he
    change range (b i) = range (b j)
    rw [← coe_basisCellVertices,← coe_basisCellVertices,he],basisTopIndex_surj b hc⟩

theorem basisTopIndex_hull (i : I) :
    simplicialTopCellHull (basisUnionMesh b hc).complex (basisTopIndex b hc i)=basisHull b i := by
  change convexHull ℝ (basisCellVertices (b i):Set (E d))=_
  rw [coe_basisCellVertices]; rfl

include hc in
/-- Whole-hull containment cannot hold across distinct full cells of a
conforming family: an interior point would force all vertices to match. -/
theorem basisHull_interior_disjoint (hDistinct : Function.Injective (fun i=>range (b i)))
    (i j : I) (hij:i≠j) : Disjoint (interior (basisHull b i)) (basisHull b j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hs : range (b i) ⊆ range (b j) := by
    rintro y ⟨a,rfl⟩
    have hp:0<(b i).coord a x:=by
      rw [basisHull,AffineBasis.interior_convexHull] at hx; exact hx a
    exact positiveSupport_vertices_mem b hc i j (interior_subset hx) hy a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  have hsub : basisCellVertices (b i) ⊆ basisCellVertices (b j) := by
    intro y hy
    change y∈(basisCellVertices (b j):Set (E d))
    rw [coe_basisCellVertices]
    apply hs
    change y∈(basisCellVertices (b i):Set (E d)) at hy
    rwa [coe_basisCellVertices] at hy
  have he:=Finset.eq_of_subset_of_card_le hsub (by rw [basisCell_card,basisCell_card])
  apply hij
  apply hDistinct
  change range (b i) = range (b j)
  rw [← coe_basisCellVertices,← coe_basisCellVertices,he]

/-- Connectedness of the actual open finite union. Each cell-interior is
connected, and a point of its closed hull in the open union has every
open neighborhood meeting that interior. Thus an open separation is
constant on every cell and propagates through actual interior links. -/
theorem basisUnion_connected_of_links [Nonempty I]
    (R : I→I→Prop) (hlink : ∀ i j, R i j →
      ∃ x∈interior (basisUnion b),x∈basisHull b i ∧ x∈basisHull b j)
    (hconn : ∀ i j, Relation.ReflTransGen R i j) : IsConnected (interior (basisUnion b)) := by
  have hne(i:I):(interior (basisHull b i)).Nonempty:=
    ⟨Finset.univ.centroid ℝ (b i),(b i).centroid_mem_interior_convexHull⟩
  have hsub(i:I):interior (basisHull b i)⊆interior (basisUnion b):=
    interior_mono (subset_iUnion _ i)
  refine ⟨(hne (Classical.choice inferInstance)).mono (hsub _),?_⟩
  intro U V hU hV hcover hUmeet hVmeet
  by_contra hn
  have hdis : ∀ x∈interior (basisUnion b), x∈U → x∉V := by
    intro x hx hu hv
    exact hn ⟨x,hx,hu,hv⟩
  let inU : I→Prop := fun i => (interior (basisHull b i)∩U).Nonempty
  have fromClosure (i:I) {W:Set (E d)} (hW:IsOpen W) {x:E d}
      (hx:x∈basisHull b i) (hxW:x∈W) : (interior (basisHull b i)∩W).Nonempty := by
    have hcl:x∈closure (interior (basisHull b i)):=by rwa [basisHull_regular]
    obtain ⟨y,hyW,hy⟩:=mem_closure_iff.1 hcl W hW hxW
    exact ⟨y,hy,hyW⟩
  have noBoth (i:I) (h:inU i) : ¬(interior (basisHull b i)∩V).Nonempty := by
    intro hv
    have hp : IsPreconnected (interior (basisHull b i)) := (convex_convexHull ℝ _).interior.isPreconnected
    obtain ⟨x,hx,hu,hv'⟩:=hp U V hU hV ((hsub i).trans hcover) h hv
    exact hdis x (hsub i hx) hu hv'
  have classify (i:I) (h:inU i) {x:E d} (hx:x∈interior (basisUnion b)) (hi:x∈basisHull b i) : x∈U := by
    rcases hcover hx with hu|hv
    · exact hu
    · exact (noBoth i h (fromClosure i hV hi hv)).elim
  have propagate (i j:I) (hij:R i j) (hi:inU i) : inU j := by
    obtain ⟨x,hx,hxi,hxj⟩:=hlink i j hij
    exact fromClosure j hU hxj (classify i hi hx hxi)
  obtain ⟨x,hx,hxU⟩:=hUmeet
  obtain ⟨i,hxi⟩:=mem_iUnion.mp (interior_subset hx)
  have hi:inU i:=fromClosure i hU hxi hxU
  have all(j:I):inU j:=by
    have hj:=hconn i j
    induction hj with
    | refl=>exact hi
    | tail _ hstep ih=>exact propagate _ _ hstep ih
  obtain ⟨y,hy,hyV⟩:=hVmeet
  obtain ⟨j,hyj⟩:=mem_iUnion.mp (interior_subset hy)
  exact hdis y hy (classify j (all j) hy hyj) hyV

/-- Generic removal lemma for constructed regular closed finite unions.
The avoidance hypothesis refers to actual cell interiors, not merely
null measure of an overlap. -/
theorem interior_union_remove (F C P : Set (E d)) (hC:IsClosed C)
    (hcover:P=F∪C) (havoid:Disjoint (interior F) C) : interior F=interior P\C := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨interior_mono (by rw [hcover]; exact subset_union_left) hx,
      fun hc=>Set.disjoint_left.mp havoid hx hc⟩
  · apply interior_maximal _ (isOpen_interior.sdiff hC)
    rintro x ⟨hx,hn⟩
    have he:=interior_subset hx
    rw [hcover] at he
    exact he.resolve_right hn

end RitzPk
