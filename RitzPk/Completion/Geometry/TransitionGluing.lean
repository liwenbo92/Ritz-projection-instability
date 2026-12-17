import RitzPk.Completion.Geometry.TransitionPrescription

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Transition
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set
open scoped Classical

variable {d a b k l : ℕ}

/-- An excluded finer box is born from a box incident to a wall.
The parent contains its entire closed child. -/
theorem shallow_parent {w : Addr d (k+1)} (hw : ¬ Deep w 2) :
    ∃ v : Addr d k, ¬ Deep v 1 ∧ box w ⊆ box v := by
  have hn : 2^(k+1) = 2^k * 2 := pow_succ _ _
  let v : Addr d k := fun i => ⟨(w i).val / 2,by have := (w i).isLt; omega⟩
  have hv (i : Fin d) : 2*(v i).val ≤ (w i).val ∧ (w i).val+1 ≤ 2*(v i).val+2 := by
    change 2*((w i).val / 2) ≤ (w i).val ∧ (w i).val+1 ≤ 2*((w i).val / 2)+2
    omega
  refine ⟨v,fun h => hw ?_,?_⟩
  · intro i
    have h₁ := hv i
    have h₂ := h i
    omega
  · intro x hx i
    have hl : 2*(v i : ℝ) ≤ w i := by exact_mod_cast (hv i).1
    have hu : (w i : ℝ)+1 ≤ 2*(v i : ℝ)+2 := by exact_mod_cast (hv i).2
    have hi := hx i
    rw [scale_succ] at hi
    constructor <;> linarith only [hi.1,hi.2,hl,hu]

theorem deep_child {x : Point d} {v : Addr d k} (hv : Deep v 1) (hx : x ∈ box v) :
    ∃ w : Addr d (k+1), Deep w 2 ∧ x ∈ box w := by
  obtain ⟨w,hw,hr⟩ := parent_child hx
  refine ⟨w,?_,hw⟩
  intro i
  have hn : 2^(k+1) = 2^k * 2 := pow_succ _ _
  have h₁ := hv i
  have h₂ := hr i
  omega

theorem adjacent_traces {x : Point d} (hx : x ∈ ⋃₀ layer d a b k)
    (hy : x ∈ ⋃₀ layer d a b (k+1)) :
    x ∈ (outsideGrid d a b k).space ∧ x ∈ (insideGrid d a b (k+1)).space := by
  obtain ⟨v,hv,hxv⟩ := in_layer.mp hx
  obtain ⟨w,hw,hyw⟩ := in_layer.mp hy
  have hl : k < b := hw.hi
  obtain ⟨u,hu,hwu⟩ := shallow_parent (hw.outer_after (Nat.lt_succ_of_le hv.lo))
  obtain ⟨z,hz,hxz⟩ := deep_child (hv.stop_before hl) hxv
  obtain ⟨P,hP,hPu,hxP⟩ := layer_cut hx (hwu hyw)
  obtain ⟨Q,hQ,hQz,hxQ⟩ := layer_cut hy hxz
  rw [outside_space,inside_space]
  exact ⟨⟨P,⟨hP,hl,u,hu,hPu⟩,hxP⟩,⟨Q,⟨hQ,Or.inr ⟨z,hz,hQz⟩⟩,hxQ⟩⟩

theorem common_face (K L G : Mesh d) {x : Point d}
    (hK : K ≤ G) (hL : L ≤ G) (hx : x ∈ K.space) (hy : x ∈ L.space) :
    ∃ u ∈ K.faces, u ∈ L.faces ∧ x ∈ convexHull ℝ (u : Cell d) := by
  obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨t,ht,hxt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hy
  have hh : x ∈ convexHull ℝ ((s ∩ t : Finset (Point d)) : Cell d) := by
    rw [Finset.coe_inter]
    exact G.inter_subset_convexHull (hK hs) (hL ht) ⟨hxs,hxt⟩
  have hn : (s ∩ t).Nonempty := convexHull_nonempty_iff.mp ⟨x,hh⟩
  exact ⟨_,K.down_closed hs Finset.inter_subset_left hn,
    L.down_closed ht Finset.inter_subset_right hn,hh⟩

variable {K L : Mesh d}

theorem meet_asc (hK : Fills a b k K) (hL : Fills a b l L) (h : k ≤ l) {x : Point d}
    (hx : x ∈ K.space) (hy : x ∈ L.space) (heq : k = l → K = L) :
    ∃ u ∈ K.faces, u ∈ L.faces ∧ x ∈ convexHull ℝ (u : Cell d) := by
  rcases lt_or_eq_of_le h with h | h
  · rw [hK.space] at hx
    rw [hL.space] at hy
    obtain ⟨v,hv,hxv⟩ := in_layer.mp hx
    obtain ⟨w,hw,hyw⟩ := in_layer.mp hy
    have hlev : l = k+1 := le_antisymm (balance_le hv hw hxv hyw) h
    subst l
    have ht := adjacent_traces hx hy
    obtain ⟨s,hs,hs',hxs⟩ := common_face (outsideGrid d a b k)
      (insideGrid d a b (k+1)) (standard d (k+1))
      (fun _ hs => hs.1) (fun _ hs => hs.1) ht.1 ht.2
    exact ⟨s,hK.outside hs,hL.inside hs',hxs⟩
  · rw [← heq h]
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact ⟨s,hs,hs,hxs⟩

variable {A : ℕ → Mesh d}

theorem meet (hA : ∀ n, Fills a b n (A n)) {x : Point d}
    (hx : x ∈ (A k).space) (hy : x ∈ (A l).space) :
    ∃ u ∈ (A k).faces, u ∈ (A l).faces ∧ x ∈ convexHull ℝ (u : Cell d) := by
  rcases le_total k l with h | h
  · exact meet_asc (hA k) (hA l) h hx hy (congrArg A)
  · obtain ⟨u,hu,hv,hxu⟩ := meet_asc (hA l) (hA k) h hy hx (congrArg A)
    exact ⟨u,hv,hu,hxu⟩

/-- Cross-layer conformity, including intersections of arbitrary
lower-dimensional simplices. -/
theorem cross (hA : ∀ n, Fills a b n (A n)) (k : ℕ) (_hk : k ∈ Icc a b)
    (l : ℕ) (_hl : l ∈ Icc a b) (s : Finset (Point d)) (hs : s ∈ (A k).faces)
    (t : Finset (Point d)) (ht : t ∈ (A l).faces) :
    convexHull ℝ (s : Cell d) ∩ convexHull ℝ (t : Cell d) ⊆
      convexHull ℝ ((s : Cell d) ∩ (t : Cell d)) := by
  rintro x ⟨hx,hy⟩
  obtain ⟨u,hu,hv,hxu⟩ := meet (k := k) (l := l) hA
    (_root_.Geometry.SimplicialComplex.convexHull_subset_space hs hx)
    (_root_.Geometry.SimplicialComplex.convexHull_subset_space ht hy)
  have hxv : x ∈ convexHull ℝ ((t ∩ u : Finset (Point d)) : Cell d) := by
    rw [Finset.coe_inter]
    exact (A l).inter_subset_convexHull ht hv ⟨hy,hxu⟩
  have hne : (t ∩ u).Nonempty := convexHull_nonempty_iff.mp ⟨x,hxv⟩
  have hs' := (A k).down_closed hu Finset.inter_subset_right hne
  have hx' := (A k).inter_subset_convexHull hs hs' ⟨hx,hxv⟩
  apply convexHull_mono _ hx'
  exact fun _ h => ⟨h.1,(Finset.mem_inter.mp h.2).1⟩

def assembled (hA : ∀ n, Fills a b n (A n)) : Mesh d :=
  unionComplex (Icc a b) A (cross hA)

theorem assembled_finite (hA : ∀ n, Fills a b n (A n)) : (assembled hA).faces.Finite :=
  unionComplex_finite_faces _ _ _ (finite_Icc _ _) (fun k _ => (hA k).finite)

theorem assembled_space (hab : a ≤ b) (hA : ∀ n, Fills a b n (A n)) :
    (assembled hA).space = unitCube d := by
  rw [assembled,unionComplex_space]
  ext x
  constructor
  · intro hx
    obtain ⟨k,_,hk⟩ := mem_iUnion₂.mp hx
    rw [(hA k).space] at hk
    obtain ⟨v,_,hv⟩ := in_layer.mp hk
    exact box_subset v hv
  · intro hx
    rw [← cover hab] at hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx
    have hv := q.2.property
    refine mem_iUnion₂.mpr ⟨q.1.val,⟨hv.lo,hv.hi⟩,?_⟩
    rw [(hA _).space]
    exact in_layer.mpr ⟨q.2.val,hv,hq⟩

theorem assembled_parent (hA : ∀ n, Fills a b n (A n)) {s : Finset (Point d)}
    (hs : s ∈ (assembled hA).faces) :
    ∃ (k : ℕ) (v : Addr d k) (σ : Order d), Leaf a b v ∧
      convexHull ℝ (s : Cell d) ⊆ cell v σ := by
  obtain ⟨k,_,hs⟩ := hs
  obtain ⟨P,hP,hsub⟩ := (hA k).sub s hs
  obtain ⟨_,⟨v,hv,σ,rfl⟩,hp⟩ := polytopalFaceClosure_subset_original hP
  exact ⟨k,v,σ,hv,convexHull_min (hsub.trans hp) (convex_convexHull ℝ _)⟩

/-- Every exposed face of every parent in the selected layer is
covered by simplices of the assembled mesh lying on that face. -/
theorem assembled_exact (hA : ∀ n, Fills a b n (A n)) (hk : k ∈ Icc a b)
    (P : Cell d) (hP : P ∈ layer d a b k) :
    (restrictComplex (assembled hA) P).space = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,⟨_,hs⟩,hx⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact convexHull_min hs (polytopalFaceClosure_convex_compact tops_poly hP).1 hx
  · intro hx
    have h : x ∈ (restrictComplex (A k) P).space := by rw [(hA k).exactCell _ hP]; exact hx
    obtain ⟨s,⟨hs,hsP⟩,hx⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp h
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,⟨⟨k,hk,hs⟩,hsP⟩,hx⟩

end RitzPk.Completion.Geometry.Transition
