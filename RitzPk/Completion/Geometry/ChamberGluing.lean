import RitzPk.Completion.Geometry.ChamberPrescription

/-! The two sides of a successive-layer contact are seen in the same
grid complex. Carry the exact vertex labels through the union. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Chamber
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set
open Transition (Point Addr Mesh Cell Order box cell standard cell_cover cell_exposed
  cell_nonempty cell_subset box_subset common_face UsesCenters generated_local)
open scoped Classical

variable {d a b k l : ℕ}

theorem adjacent_traces {x : Point d} (hx : x ∈ ⋃₀ layer d a b k)
    (hy : x ∈ ⋃₀ layer d a b (k+1)) :
    x ∈ (outsideGrid d a b k).space ∧ x ∈ (insideGrid d a b (k+1)).space := by
  obtain ⟨v,hv,hxv⟩ := in_layer.mp hx
  obtain ⟨w,hw,hyw⟩ := in_layer.mp hy
  have hl : k < b := hw.hi
  obtain ⟨u,hu,hwu⟩ := shallow_parent hw hv.lo
  obtain ⟨z,hz,hxz⟩ := deep_child (hv.stop_before hl) hxv
  obtain ⟨P,hP,hPu,hxP⟩ := layer_cut hx (hwu hyw)
  obtain ⟨Q,hQ,hQz,hxQ⟩ := layer_cut hy hxz
  rw [outside_space,inside_space]
  exact ⟨⟨P,⟨hP,hl,u,hu,hPu⟩,hxP⟩,⟨Q,⟨hQ,Or.inr ⟨z,hz,hQz⟩⟩,hxQ⟩⟩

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
  refine convexHull_mono ?_ hx'
  intro z hz
  exact ⟨hz.1, (Finset.mem_inter.mp hz.2).1⟩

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
    obtain ⟨k,v,hv,hxv⟩ := cover hab hx
    refine mem_iUnion₂.mpr ⟨k,⟨hv.lo,hv.hi⟩,?_⟩
    rw [(hA _).space]
    exact in_layer.mpr ⟨v,hv,hxv⟩

theorem assembled_parent (hA : ∀ n, Fills a b n (A n)) {s : Finset (Point d)}
    (hs : s ∈ (assembled hA).faces) :
    ∃ (k : ℕ) (v : Addr d k) (σ : Order d), Leaf a b v ∧
      convexHull ℝ (s : Cell d) ⊆ cell v σ := by
  obtain ⟨k,_,hs⟩ := hs
  obtain ⟨P,hP,hsub⟩ := (hA k).sub s hs
  obtain ⟨_,⟨v,hv,σ,rfl⟩,hp⟩ := polytopalFaceClosure_subset_original hP
  exact ⟨k,v,σ,hv,convexHull_min (hsub.trans hp) (convex_convexHull ℝ _)⟩

theorem assembled_centers (hA : ∀ n, Fills a b n (A n)) :
    UsesCenters a b (assembled hA) := by
  rintro s ⟨k,_,hs⟩ _
  obtain ⟨P,hP,hsp⟩ := (hA k).sub s hs
  obtain ⟨_,⟨v,hv,σ,rfl⟩,hp⟩ := polytopalFaceClosure_subset_original hP
  refine ⟨k,hv.lo,hv.hi,v,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact generated_local ((hA k).generated s hs x hx) v (cell_subset v σ (hp (hsp hx)))

theorem kept_cell {v : Addr d k} (hv : Leaf a b v) (hd : k = b ∨ Deep v 8)
    (σ : Order d) : cell v σ ∈ kept d a b k := by
  have ht : cell v σ ∈ tops d a b k := ⟨v,hv,σ,rfl⟩
  exact ⟨original_mem_polytopalFaceClosure ht (cell_nonempty v σ),
    hd.imp_right fun h => ⟨v,h,cell_subset v σ⟩⟩

theorem kept_mem (hA : ∀ n, Fills a b n (A n)) {v : Addr d k} (hv : Leaf a b v)
    (hd : k = b ∨ Deep v 8) (σ : Order d) {s : Finset (Point d)}
    (hne : s.Nonempty) (hsub : (s : Cell d) ⊆ range (Transition.basis v σ)) :
    s ∈ (assembled hA).faces := by
  refine ⟨k,⟨hv.lo,hv.hi⟩,(hA k).inside ?_⟩
  exact ⟨(Transition.standard_mem _).mpr ⟨hne,v,σ,hsub⟩,_,kept_cell hv hd σ,
    hsub.trans (subset_convexHull ℝ _)⟩

/-- The identity is for the full vertex restriction, even when a set
of boundary vertices spans a chord through the interior. -/
theorem assembled_rim (hab : a ≤ b) (hA : ∀ n, Fills a b n (A n)) :
    restrictComplex (assembled hA) (frontier (base d)) =
      restrictComplex (standard d b) (frontier (base d)) := by
  ext s
  constructor
  · rintro ⟨⟨k,_,hs⟩,hsR⟩
    obtain ⟨x,hx⟩ := (A k).nonempty_of_mem_faces hs
    have hxl := (A k).subset_space hs hx
    rw [(hA k).space] at hxl
    obtain ⟨v,hv,hxv⟩ := in_layer.mp hxl
    have he := terminal hv hxv (hsR hx)
    subst k
    refine ⟨(hA b).prescribed s hs ?_,hsR⟩
    intro y hy
    have hyl := (A b).subset_space hs hy
    rw [(hA b).space] at hyl
    obtain ⟨w,hw,hyw⟩ := in_layer.mp hyl
    obtain ⟨σ,hσ⟩ := cell_cover hyw
    exact ⟨_,kept_cell hw (Or.inl rfl) σ,hσ⟩
  · rintro ⟨hs,hsR⟩
    obtain ⟨hne,v,σ,hsv⟩ := (Transition.standard_mem _).mp hs
    obtain ⟨x,hx⟩ := hne
    have hxv := cell_subset v σ (subset_convexHull ℝ _ (hsv hx))
    have hv := terminal_box hab hxv (hsR hx)
    exact ⟨kept_mem hA hv (Or.inl rfl) σ ⟨x,hx⟩ hsv,hsR⟩

/-- First restrict to the identity chamber. A point on a shared
skeleton is covered by the exposed-face argument, including at corners. -/
theorem ordered_cover (hab : a ≤ b) (hA : ∀ n, Fills a b n (A n)) :
    (restrictComplex (assembled hA) (base d)).space = base d := by
  have hp : ∀ s ∈ (assembled hA).faces, ∃ σ : Order d,
      convexHull ℝ (s : Cell d) ⊆ orderedUnitSimplex σ := by
    intro s hs
    obtain ⟨k,v,σ,_,h⟩ := assembled_parent hA hs
    exact ⟨_,h.trans (Transition.chamber_contains v σ)⟩
  exact Transition.skeleton (assembled_space hab hA) hp (Equiv.refl (Fin d)) (base d)
    (IsExposed.refl _)

end RitzPk.Completion.Geometry.Chamber
