import RitzPk.Geometry.AffineExpressionTriangulation
import RitzMain.Geometry.PolytopeSupportingHalfspaces
import Mathlib.Topology.Algebra.ContinuousAffineEquiv

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.PolyhedralNeighborhoods
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def halfspaceIntersection (A : Finset (Form E)) : Set E :=
  {x | ∀ q ∈ A, q.eval x ≤ 0}

/-- The supporting planes are produced from actual finite vertices and
a proved nonempty interior. No halfspace-representation premise occurs. -/
theorem finite_vertex_hull_halfspaces (V : Finset E)
    (hint : (interior (convexHull ℝ (V : Set E))).Nonempty) :
    ∃ A : Finset (Form E), convexHull ℝ (V : Set E)=halfspaceIntersection A := by
  obtain ⟨z,hz⟩ := hint
  let T : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-z)
  let W : Finset E := V.image T
  have hW : convexHull ℝ (W : Set E)=T '' convexHull ℝ (V : Set E) := by
    have hcoe : (W : Set E)=T '' (V : Set E) := by ext x; simp [W]
    rw [hcoe]
    exact (T.toAffineEquiv.toAffineMap.image_convexHull _).symm
  have h0 : (0 : E) ∈ interior (convexHull ℝ (W : Set E)) := by
    rw [hW]
    change (0 : E) ∈ interior (T.toHomeomorph '' convexHull ℝ (V : Set E))
    rw [← T.toHomeomorph.image_interior]
    refine ⟨z,hz,?_⟩
    change -z+z=0
    exact neg_add_cancel z
  letI : Fintype (PolytopeSupportIndex W) := Fintype.ofFinite _
  let l : PolytopeSupportIndex W → E →L[ℝ] ℝ := polytopeSupportFunctional W h0
  have hmem (x : E) : x ∈ convexHull ℝ (V : Set E) ↔
      ∀ G : PolytopeSupportIndex W, l G x ≤ 1+l G z := by
    have himage : x ∈ convexHull ℝ (V : Set E) ↔ T x ∈ convexHull ℝ (W : Set E) := by
      rw [hW]
      constructor
      · exact fun hx => ⟨x,hx,rfl⟩
      · rintro ⟨y,hy,he⟩
        simpa only [T.injective he] using hy
    rw [himage,mem_convexHull_iff_supportFunctional_le_one W h0]
    apply forall_congr'
    intro G
    change l G (-z+x) ≤ 1 ↔ l G x ≤ 1+l G z
    rw [map_add,map_neg]
    constructor <;> intro h <;> linarith
  let q : PolytopeSupportIndex W → Form E := fun G => ⟨l G,-(1+l G z)⟩
  refine ⟨Finset.univ.image q,?_⟩
  ext x
  rw [hmem]
  constructor
  · intro hx a ha
    obtain ⟨G,_,rfl⟩ := Finset.mem_image.mp ha
    change l G x+(-(1+l G z)) ≤ 0
    linarith [hx G]
  · intro hx G
    have h := hx (q G) (Finset.mem_image.mpr ⟨G,Finset.mem_univ _,rfl⟩)
    change l G x+(-(1+l G z)) ≤ 0 at h
    linarith

/-- This restriction is valid for arbitrary selected closed carriers,
including unions of several convex polytopes. -/
def hullRestriction (K : _root_.Geometry.SimplicialComplex ℝ E) (P : Set E) :
    _root_.Geometry.SimplicialComplex ℝ E := by
  refine {
    faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ P}
    isRelLowerSet_faces := ?_
    indep := fun hs => K.indep hs.1
    inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  intro s hs
  refine ⟨K.nonempty_of_mem_faces hs.1,?_⟩
  intro t hts htne
  refine ⟨K.down_closed hs.1 hts htne,?_⟩
  exact (convexHull_mono (show (t : Set E) ⊆ (s : Set E) from hts)).trans hs.2

theorem hullRestriction_finite (K : _root_.Geometry.SimplicialComplex ℝ E)
    (P : Set E) (hK : K.faces.Finite) : (hullRestriction K P).faces.Finite :=
  hK.subset (fun _ hs => hs.1)

theorem hullRestriction_space_subset (K : _root_.Geometry.SimplicialComplex ℝ E)
    (P : Set E) : (hullRestriction K P).space ⊆ P := by
  intro x hx
  obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact hs.2 hxs

theorem hullRestriction_space_mono (K : _root_.Geometry.SimplicialComplex ℝ E)
    {P Q : Set E} (hPQ : P ⊆ Q) :
    (hullRestriction K P).space ⊆ (hullRestriction K Q).space := by
  intro x hx
  obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,⟨hs.1,hs.2.trans hPQ⟩,hxs⟩

/-- Since all selections use one ambient complex, every union retains
the actual simplicial face-incidence relations without a new gluing axiom. -/
theorem hullRestriction_space_iUnion {ι : Type*}
    (K : _root_.Geometry.SimplicialComplex ℝ E) (P : ι → Set E)
    (hP : ∀ i, (hullRestriction K (P i)).space=P i) :
    (hullRestriction K (⋃ i, P i)).space=⋃ i, P i := by
  apply Subset.antisymm (hullRestriction_space_subset K _)
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  apply hullRestriction_space_mono K (subset_iUnion P i)
  rwa [hP i]

/-- A common finite simplicial complex is constructed from the finite
vertex data. Every original polytope has an exact whole-simplex
subcomplex; no pairwise face-to-face hypothesis on the original family
is required because the produced hyperplane arrangement supplies it. -/
theorem finite_polytope_common_triangulation {ι : Type*} [Fintype ι]
    [FiniteDimensional ℝ E] (P : ι → Set E)
    (hpoly : ∀ i, ∃ V : Finset E, convexHull ℝ (V : Set E)=P i)
    (hint : ∀ i, (interior (P i)).Nonempty) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.faces.Finite ∧
      (∀ i, (hullRestriction L (P i)).space=P i) ∧
      (∀ i, (hullRestriction L (P i)).faces.Finite) := by
  choose V hV using hpoly
  let W : Finset E := Finset.univ.biUnion V
  let B : Set E := convexHull ℝ (W : Set E)
  have hPB (i : ι) : P i ⊆ B := by
    rw [← hV i]
    apply convexHull_mono
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  have hex (i : ι) : ∃ A : Finset (Form E), P i=halfspaceIntersection A := by
    rw [← hV i]
    exact finite_vertex_hull_halfspaces (V i) (by rw [hV i]; exact hint i)
  choose A hA using hex
  let T : Finset (Form E) := Finset.univ.biUnion A
  let l : T → E →L[ℝ] ℝ := fun q => q.val.lin
  let c : T → ℝ := fun q => -q.val.c
  let C : Set (Set E) := finiteHyperplaneArrangement B l c
  have hB : ∃ V : Finset E, convexHull ℝ (V : Set E)=B := ⟨W,rfl⟩
  have hconv (F : Set E) (hF : F ∈ C) : Convex ℝ F :=
    (finiteHyperplaneArrangement_convex_compact hB l c hF).1
  obtain ⟨L,hL,hLf,hcell,hsub⟩ := exists_arrangement_triangulation C
    (finite_finiteHyperplaneArrangement B l c) (fun _ hF => hF.1)
    (fun _ hF => finiteHyperplaneArrangement_finite_vertex_hull hB l c hF)
    (fun _ hF _ hG => finiteHyperplaneArrangement_inter_isExposed B l c hF hG)
  have hcover (i : ι) (x : E) (hx : x ∈ P i) :
      ∃ F ∈ C, x ∈ F ∧ F ⊆ P i := by
    let σ : T → Bool := fun q => decide (l q x ≤ c q)
    have hxcell : x ∈ hyperplaneSignCell B l c σ := by
      rw [mem_hyperplaneSignCell]
      refine ⟨hPB i hx,?_⟩
      intro q
      by_cases hq : l q x ≤ c q
      · simp [σ,hq]
      · simpa [σ,hq] using le_of_lt (lt_of_not_ge hq)
    refine ⟨hyperplaneSignCell B l c σ,⟨⟨x,hxcell⟩,σ,rfl⟩,hxcell,?_⟩
    intro y hy
    rw [hA i]
    intro q hq
    have hqT : q ∈ T := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩
    let j : T := ⟨q,hqT⟩
    have hxq : q.eval x ≤ 0 := by
      have hx' : x ∈ halfspaceIntersection (A i) := by rwa [← hA i]
      exact hx' q hq
    have hsign : σ j=true := by
      have hj : l j x ≤ c j := by
        change q.lin x ≤ -q.c
        dsimp [Form.eval] at hxq
        linarith
      simp [σ,hj]
    have hyq := ((mem_hyperplaneSignCell B l c σ y).mp hy).2 j
    rw [hsign] at hyq
    change q.lin y ≤ -q.c at hyq
    change q.lin y+q.c ≤ 0
    linarith
  have hrestrict (i : ι) : (hullRestriction L (P i)).space=P i := by
    apply Subset.antisymm (hullRestriction_space_subset L _)
    intro x hx
    obtain ⟨F,hF,hxF,hFP⟩ := hcover i x hx
    have hxK : x ∈ (restrictComplex L F).space := by rwa [hcell F hF]
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxK
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨s,⟨hs.1,(convexHull_min hs.2 (hconv F hF)).trans hFP⟩,hxs⟩
  exact ⟨L,hLf,hrestrict,fun i => hullRestriction_finite L (P i) hLf⟩

end RitzPk.Completion.PolyhedralNeighborhoods
