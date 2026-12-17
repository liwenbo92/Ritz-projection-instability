import RitzPk.Completion.Geometry.TransitionGluing

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Transition
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set
open RitzMain.Analysis.ScaleSelection
open scoped Classical

variable {d a b k : ℕ} {A : ℕ → Mesh d}

theorem wall_layer {x : Point d} (hx : Wall x) {v : Addr d b} (hab : a ≤ b)
    (hv : x ∈ box v) : Leaf a b v ∧ (b = b ∨ Deep v 2) :=
  ⟨terminal_at_wall hab hv hx,Or.inl rfl⟩

theorem protected_layer {x : Point d} {v : Addr d a} (hd : Deep v 3) (hx : x ∈ box v)
    {w : Addr d a} (hab : a ≤ b) (hw : x ∈ box w) :
    Leaf a b w ∧ (a = b ∨ Deep w 2) := by
  have hs : StrictClear a (↑(2:ℕ) : ℝ) x := (hd.clear hx).weaken (by norm_num)
  have hdw : Deep w 2 := hs.deep hw
  exact ⟨⟨le_rfl,hab,Or.inr (hdw.mono (by decide)),Or.inl rfl⟩,Or.inr hdw⟩

theorem protected_level {x : Point d} {v : Addr d a} (hd : Deep v 3) (hx : x ∈ box v)
    {w : Addr d k} (hw : Leaf a b w) (hy : x ∈ box w) : k = a := by
  have hs : StrictClear a 2 x := (hd.clear hx).weaken (by norm_num)
  by_contra h
  apply hw.outer_after (lt_of_le_of_ne hw.lo (Ne.symm h))
  exact StrictClear.deep (m := 2) (by simpa using hs.finer hw.lo) hy

theorem kept_cell {v : Addr d k} (hv : Leaf a b v) (hd : k = b ∨ Deep v 2)
    (σ : Order d) : cell v σ ∈ kept d a b k := by
  have ht : cell v σ ∈ tops d a b k := ⟨v,hv,σ,rfl⟩
  exact ⟨original_mem_polytopalFaceClosure ht (cell_nonempty v σ),
    hd.imp_right fun h => ⟨v,h,cell_subset v σ⟩⟩

/-- General exact restriction test. It suffices to check the selected
level, including every uniform box touching the specified locus. -/
theorem assembled_trace (hA : ∀ n, Fills a b n (A n)) (hk : k ∈ Icc a b)
    (R : Cell d)
    (honly : ∀ x ∈ R, ∀ l (v : Addr d l), Leaf a b v → x ∈ box v → l = k)
    (hkeep : ∀ x ∈ R, ∀ v : Addr d k, x ∈ box v → Leaf a b v ∧ (k = b ∨ Deep v 2)) :
    restrictComplex (assembled hA) R = restrictComplex (standard d k) R := by
  ext s
  constructor
  · rintro ⟨⟨l,_,hs⟩,hsR⟩
    obtain ⟨x,hx⟩ := (A l).nonempty_of_mem_faces hs
    have hxl := (A l).subset_space hs hx
    rw [(hA l).space] at hxl
    obtain ⟨v,hv,hxv⟩ := in_layer.mp hxl
    have he := honly x (hsR hx) l v hv hxv
    subst l
    refine ⟨(hA k).prescribed s hs ?_,hsR⟩
    intro y hy
    have hyl := (A k).subset_space hs hy
    rw [(hA k).space] at hyl
    obtain ⟨w,hw,hyw⟩ := in_layer.mp hyl
    obtain ⟨σ,hσ⟩ := cell_cover hyw
    exact ⟨_,kept_cell hw (hkeep y (hsR hy) w hyw).2 σ,hσ⟩
  · rintro ⟨hs,hsR⟩
    obtain ⟨hne,v,σ,hsv⟩ := (standard_mem _).mp hs
    obtain ⟨x,hx⟩ := hne
    have hsc : (s : Cell d) ⊆ cell v σ := hsv.trans (subset_convexHull ℝ _)
    have hh := hkeep x (hsR hx) v (cell_subset v σ (hsc hx))
    exact ⟨⟨k,hk,(hA k).inside ⟨hs,_,kept_cell hh.1 hh.2 σ,hsc⟩⟩,hsR⟩

def rootAddr (d : ℕ) : Addr d 0 := fun _ => ⟨0,by decide⟩

theorem root_cell (σ : Order d) : cell (rootAddr d) σ = orderedUnitSimplex σ := by
  ext x
  have h : localGridCoordinates (rootAddr d) x = x := by
    funext i
    simp [localGridCoordinates,rootAddr]
  rw [mem_cell,h]

/-- A common coarse chamber exists even on the old skeleton. Hence the
restriction to *every* old exposed face covers that face, with no
generic-point or almost-everywhere exception. -/
theorem skeleton {K : Mesh d} (hspace : K.space = unitCube d)
    (hparent : ∀ s ∈ K.faces, ∃ σ : Order d, convexHull ℝ (s : Cell d) ⊆ orderedUnitSimplex σ)
    (τ : Order d) (F : Cell d) (hF : IsExposed ℝ (orderedUnitSimplex τ) F) :
    (restrictComplex K F).space = F := by
  have hroot := cell_poly (rootAddr d) τ
  rw [root_cell] at hroot
  obtain ⟨V,hV⟩ := exposed_face_finite_vertex_hull hroot hF
  have hc : Convex ℝ F := hV ▸ convex_convexHull ℝ (V : Cell d)
  ext x
  constructor
  · intro hx
    obtain ⟨s,⟨_,hs⟩,hx⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact convexHull_min hs hc hx
  · intro hx
    have hxK : x ∈ K.space := by rw [hspace]; exact (hF.subset hx).1
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxK
    obtain ⟨σ,hσ⟩ := hparent s hs
    have hm := cell_exposed (rootAddr d) (rootAddr d) σ τ
    have hp := cell_poly (rootAddr d) σ
    rw [root_cell,root_cell] at hm
    rw [root_cell] at hp
    have he : IsExposed ℝ (orderedUnitSimplex σ) (orderedUnitSimplex σ ∩ F) :=
      isExposed_inter_with_face_of_other_cell hp hm hF (Subset.refl _)
    let t := s.filter fun y => y ∈ F
    have ht : (t : Cell d) = (s : Cell d) ∩ F := by ext y; simp [t]
    have hxt : x ∈ convexHull ℝ (t : Cell d) := by
      rw [ht]
      have hh : x ∈ convexHull ℝ ((s : Cell d) ∩ (orderedUnitSimplex σ ∩ F)) := by
        rw [← convexHull_inter_isExposed he hσ]
        exact ⟨hxs,hσ hxs,hx⟩
      apply convexHull_mono _ hh
      exact fun _ h => ⟨h.1,h.2.2⟩
    have hn : t.Nonempty := convexHull_nonempty_iff.mp ⟨x,hxt⟩
    refine _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨t,⟨K.down_closed hs (Finset.filter_subset _ _) hn,?_⟩,hxt⟩
    rw [ht]
    exact inter_subset_right

theorem oscillation {v : Addr d k} (hv : Leaf a b v) {x y : Point d}
    (hx : x ∈ box v) (hy : y ∈ box v) (i : Fin d) :
    |x i - y i| ≤ dyadic a := by
  apply le_trans _ (dyadic_le_of_le hv.lo)
  apply (mul_le_mul_iff_right₀ (scale_pos k)).mp
  rw [scale_dyadic,← abs_of_pos (scale_pos k),← abs_mul,abs_le]
  constructor <;> linarith only [(hx i).1,(hx i).2,(hy i).1,(hy i).2]

structure TransitionMesh (a b : ℕ) (K : Mesh d) : Prop where
  finite : K.faces.Finite
  space : K.space = unitCube d
  parent : ∀ s ∈ K.faces, ∃ (k : ℕ) (v : Addr d k) (σ : Order d),
    Leaf a b v ∧ convexHull ℝ (s : Cell d) ⊆ cell v σ
  chambers : ∀ s ∈ K.faces, ∃ σ : Order d, convexHull ℝ (s : Cell d) ⊆ orderedUnitSimplex σ
  oldFaces : ∀ σ : Order d, ∀ F : Cell d, IsExposed ℝ (orderedUnitSimplex σ) F →
    (restrictComplex K F).space = F
  localFaces : ∀ k ∈ Icc a b, ∀ P ∈ layer d a b k, (restrictComplex K P).space = P
  wall : restrictComplex K {x | Wall x} = restrictComplex (standard d b) {x | Wall x}
  block : ∀ v : Addr d a, Deep v 3 →
    restrictComplex K (box v) = restrictComplex (standard d a) (box v)

theorem TransitionMesh.upper {K : Mesh d} (h : TransitionMesh a b K) {s : Finset (Point d)}
    (hs : s ∈ K.faces) {x y : Point d} (hx : x ∈ convexHull ℝ (s : Cell d))
    (hy : y ∈ convexHull ℝ (s : Cell d)) (i : Fin d) : |x i - y i| ≤ dyadic a := by
  obtain ⟨k,v,σ,hv,hp⟩ := h.parent s hs
  exact oscillation hv (cell_subset v σ (hp hx)) (cell_subset v σ (hp hy)) i

end RitzPk.Completion.Geometry.Transition
