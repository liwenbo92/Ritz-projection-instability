import RitzPk.Completion.HighDim.FinitePolyhedralNeighborhoods
import RitzPk.Completion.HighDim.PacketNeighborhoods

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.PolyhedralNeighborhoods
open Set

/-- Convex-hull transport uses the actual affine-combination identity.
It needs neither a norm isometry nor a bundled affine equivalence. -/
theorem image_convexHull_of_mix {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V → W)
    (hmix : ∀ (x y : V) (a b : ℝ), a+b=1 → f (a • x+b • y)=a • f x+b • f y)
    (S : Set V) :
    f '' convexHull ℝ S=convexHull ℝ (f '' S) := by
  have hpre : Convex ℝ (f ⁻¹' convexHull ℝ (f '' S)) := by
    intro x hx y hy a b ha hb hab
    change f (a • x+b • y) ∈ convexHull ℝ (f '' S)
    rw [hmix x y a b hab]
    exact (convex_convexHull ℝ _) hx hy ha hb hab
  have himage : Convex ℝ (f '' convexHull ℝ S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    exact ⟨a • x+b • y,(convex_convexHull ℝ S) hx hy ha hb hab,hmix x y a b hab⟩
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hsub : S ⊆ f ⁻¹' convexHull ℝ (f '' S) :=
      fun y hy => subset_convexHull ℝ (f '' S) ⟨y,hy,rfl⟩
    exact convexHull_min hsub hpre hx
  · exact convexHull_min (image_mono (subset_convexHull ℝ S)) himage

end RitzPk.Completion.PolyhedralNeighborhoods

namespace RitzPk.PacketPacking
open Set
open RitzPk.Completion.PolyhedralNeighborhoods
open scoped Topology Classical

variable {n M : ℕ}

def boxPyramidVertices (lo hi tip : Z n) (h : ℝ) : Finset (Ambient n) :=
  insert (tip,h) (productBoxCorners lo hi 0 0)

theorem boxPyramid_finite_vertex_hull (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0)
    (hwidth : ∀ j, lo j < hi j) :
    convexHull ℝ (boxPyramidVertices lo hi tip h : Set (Ambient n))=
      boxPyramid lo hi tip h := by
  have hconv : Convex ℝ (boxPyramid lo hi tip h) := by
    rw [← closure_boxPyramidInterior lo hi tip hh hwidth]
    exact (boxPyramidInterior_convex lo hi tip h).closure
  have hbase : convexHull ℝ (productBoxCorners lo hi 0 0 : Set (Ambient n)) ⊆
      boxPyramid lo hi tip h := by
    rw [convexHull_productBoxCorners lo hi 0 0 (fun j => (hwidth j).le) le_rfl]
    rintro ⟨z,s⟩ ⟨hz,hs⟩
    have hs0 : s=0 := le_antisymm hs.2 hs.1
    subst s
    apply (boxPyramid_base lo hi tip h z).mpr
    exact fun j => hz j (mem_univ j)
  have hverts : (boxPyramidVertices lo hi tip h : Set (Ambient n)) ⊆
      boxPyramid lo hi tip h := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact boxPyramid_tip lo hi tip hh
    · exact hbase (subset_convexHull ℝ _ hx)
  apply Subset.antisymm (convexHull_min hverts hconv)
  intro x hx
  let r := pyramidLevel h x
  have hr : 0 ≤ r := hx.1
  have hr1 : r ≤ 1 := hx.2.1
  have hs : x.2=r*h := by
    dsimp [r,pyramidLevel]
    field_simp [hh]
  have htip : (tip,h) ∈ convexHull ℝ (boxPyramidVertices lo hi tip h : Set (Ambient n)) :=
    subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
  by_cases he : r=1
  · have hxTip : x=(tip,h) := by
      apply Prod.ext
      · funext j
        have hj := hx.2.2 j
        change (1-r)*lo j+r*tip j ≤ x.1 j ∧
          x.1 j ≤ (1-r)*hi j+r*tip j at hj
        rw [he] at hj
        simp only [sub_self,zero_mul,one_mul,zero_add] at hj
        exact le_antisymm hj.2 hj.1
      · simpa only [he,one_mul] using hs
    simpa only [hxTip] using htip
  · have hd : 0 < 1-r := sub_pos.mpr (lt_of_le_of_ne hr1 he)
    let z : Z n := fun j => (x.1 j-r*tip j)/(1-r)
    have hz : ∀ j, lo j ≤ z j ∧ z j ≤ hi j := by
      intro j
      have hj := hx.2.2 j
      change (1-r)*lo j+r*tip j ≤ x.1 j ∧
        x.1 j ≤ (1-r)*hi j+r*tip j at hj
      change lo j ≤ (x.1 j-r*tip j)/(1-r) ∧
        (x.1 j-r*tip j)/(1-r) ≤ hi j
      constructor
      · apply (le_div_iff₀ hd).mpr
        nlinarith [hj.1]
      · apply (div_le_iff₀ hd).mpr
        nlinarith [hj.2]
    have hbaseHull : (z,(0 : ℝ)) ∈
        convexHull ℝ (productBoxCorners lo hi 0 0 : Set (Ambient n)) := by
      rw [convexHull_productBoxCorners lo hi 0 0 (fun j => (hwidth j).le) le_rfl]
      exact ⟨fun j _ => hz j,le_rfl,le_rfl⟩
    have hbaseBig : (z,(0 : ℝ)) ∈
        convexHull ℝ (boxPyramidVertices lo hi tip h : Set (Ambient n)) :=
      convexHull_mono (fun _ hy => Finset.mem_insert_of_mem hy) hbaseHull
    have heq : (1-r) • (z,(0 : ℝ))+r • (tip,h)=x := by
      apply Prod.ext
      · funext j
        change (1-r)*((x.1 j-r*tip j)/(1-r))+r*tip j=x.1 j
        field_simp [ne_of_gt hd] <;> ring
      · change (1-r)*0+r*h=x.2
        rw [mul_zero,zero_add,← hs]
    have hmix := (convex_convexHull ℝ
      (boxPyramidVertices lo hi tip h : Set (Ambient n))) hbaseBig htip hd.le hr
        (show (1-r)+r=1 by ring)
    simpa only [heq] using hmix

theorem rootEntrance_finite_vertex_hull (hn : 0 < n) (hlarge : 100*100^n < M)
    (a : Fin 2) :
    ∃ V : Finset (Ambient n), convexHull ℝ (V : Set (Ambient n))=rootEntrance n M a := by
  exact ⟨boxPyramidVertices (portLower n a) (portUpper n a) (entranceTip n a (3/2))
    (-routingDepth M),boxPyramid_finite_vertex_hull _ _ _
      (neg_ne_zero.mpr (ne_of_gt (routingDepth_bounds hn hlarge).1))
      (portLower_lt_upper n a)⟩

theorem childEntranceLocal_finite_vertex_hull (hn : 0 < n) (hlarge : 100*100^n < M)
    (a : Fin 2) :
    ∃ V : Finset (Ambient n), convexHull ℝ (V : Set (Ambient n))=childEntranceLocal n M a := by
  exact ⟨boxPyramidVertices (portLower n a) (portUpper n a) (entranceTip n a 5)
    (routingDepth M/scale M),boxPyramid_finite_vertex_hull _ _ _
      (ne_of_gt (localEntranceHeight_bounds hn hlarge).1) (portLower_lt_upper n a)⟩

theorem childEntrance_finite_vertex_hull (hn : 0 < n) (hlarge : 100*100^n < M)
    (i : Fin (childCount n M)) (a : Fin 2) :
    ∃ V : Finset (Ambient n), convexHull ℝ (V : Set (Ambient n))=childEntrance hn hlarge i a := by
  obtain ⟨V,hV⟩ := childEntranceLocal_finite_vertex_hull hn hlarge a
  refine ⟨V.image (childProduct hn hlarge i),?_⟩
  have hcoe : (V.image (childProduct hn hlarge i) : Set (Ambient n))=
      childProduct hn hlarge i '' (V : Set (Ambient n)) := by
    ext x
    simp
  rw [hcoe,← image_convexHull_of_mix (childProduct hn hlarge i)
    (childProduct_mix hn hlarge i),hV]
  rfl

theorem routingEntrance_finite_vertex_hull (hn : 0 < n) (hlarge : 100*100^n < M)
    (b : RoutingEntranceIndex n M) :
    ∃ V : Finset (Ambient n), convexHull ℝ (V : Set (Ambient n))=
      closure (routingEntranceOpen hn hlarge b) := by
  rw [routingEntrance_closure hn hlarge]
  cases b with
  | inl a => exact rootEntrance_finite_vertex_hull hn hlarge a
  | inr ia => exact childEntrance_finite_vertex_hull hn hlarge ia.1 ia.2

theorem routingEntrance_interior_nonempty (hn : 0 < n) (hlarge : 100*100^n < M)
    (b : RoutingEntranceIndex n M) :
    (interior (closure (routingEntranceOpen hn hlarge b))).Nonempty :=
  (routingEntrance_connected hn hlarge b).1.mono
    (routingEntrance_open hn hlarge b).subset_interior_closure

end RitzPk.PacketPacking
