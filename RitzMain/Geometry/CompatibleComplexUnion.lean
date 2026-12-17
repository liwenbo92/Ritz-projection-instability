import RitzMain.Geometry.ExposedComplexGluing

/-!
Binary union of actual geometric complexes once their cross-face intersection
identity has been proved. The interface lemmas in the collar construction
derive that identity from actual exposed containers and matching traces.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def compatibleUnionComplex (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hcross : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
        convexHull ℝ ((s : Set E) ∩ (t : Set E))) :
    _root_.Geometry.SimplicialComplex ℝ E := by
  refine {
    faces := K.faces ∪ L.faces
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · intro s hs
    rcases hs with hs | hs
    · exact ⟨K.nonempty_of_mem_faces hs,
        fun _ hts htne => Or.inl (K.down_closed hs hts htne)⟩
    · exact ⟨L.nonempty_of_mem_faces hs,
        fun _ hts htne => Or.inr (L.down_closed hs hts htne)⟩
  · intro s hs
    rcases hs with hs | hs
    · exact K.indep hs
    · exact L.indep hs
  · intro s t hs ht
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact K.inter_subset_convexHull hs ht
    · exact (hcross s hs t ht).subset
    · intro x hx
      have h : x ∈ convexHull ℝ ((t : Set E) ∩ (s : Set E)) :=
        (hcross t ht s hs).subset ⟨hx.2, hx.1⟩
      have hsub : (t : Set E) ∩ (s : Set E) ⊆ (s : Set E) ∩ (t : Set E) :=
        fun _ hy => ⟨hy.2, hy.1⟩
      exact convexHull_mono hsub h
    · exact L.inter_subset_convexHull hs ht

theorem compatibleUnionComplex_mem_faces (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hcross) (s : Finset E) :
    s ∈ (compatibleUnionComplex K L hcross).faces ↔ s ∈ K.faces ∨ s ∈ L.faces := Iff.rfl

theorem compatibleUnionComplex_space (K L : _root_.Geometry.SimplicialComplex ℝ E) (hcross) :
    (compatibleUnionComplex K L hcross).space = K.space ∪ L.space := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    rcases hs with hs | hs
    · exact Or.inl (_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hxs⟩)
    · exact Or.inr (_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hxs⟩)
  · rintro (hx | hx)
    · obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
      exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, Or.inl hs, hxs⟩
    · obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
      exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, Or.inr hs, hxs⟩

theorem compatibleUnionComplex_finite_faces (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hcross) (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (compatibleUnionComplex K L hcross).faces.Finite := hK.union hL

theorem le_compatibleUnionComplex_left (K L : _root_.Geometry.SimplicialComplex ℝ E) (hcross) :
    K ≤ compatibleUnionComplex K L hcross := fun _ hs => Or.inl hs

theorem le_compatibleUnionComplex_right (K L : _root_.Geometry.SimplicialComplex ℝ E) (hcross) :
    L ≤ compatibleUnionComplex K L hcross := fun _ hs => Or.inr hs

theorem compatibleUnionComplex_restrict_left (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hcross) (R : Set E) (hL : ∀ s ∈ L.faces, (s : Set E) ⊆ R → s ∈ K.faces) :
    restrictComplex (compatibleUnionComplex K L hcross) R = restrictComplex K R := by
  ext s
  constructor
  · rintro ⟨hsK | hsL, hsR⟩
    · exact ⟨hsK, hsR⟩
    · exact ⟨hL s hsL hsR, hsR⟩
  · rintro ⟨hs, hsR⟩
    exact ⟨Or.inl hs, hsR⟩

theorem compatibleUnionComplex_restrict_right (K L : _root_.Geometry.SimplicialComplex ℝ E)
    (hcross) (R : Set E) (hK : ∀ s ∈ K.faces, (s : Set E) ⊆ R → s ∈ L.faces) :
    restrictComplex (compatibleUnionComplex K L hcross) R = restrictComplex L R := by
  ext s
  constructor
  · rintro ⟨hsK | hsL, hsR⟩
    · exact ⟨hK s hsK hsR, hsR⟩
    · exact ⟨hsL, hsR⟩
  · rintro ⟨hs, hsR⟩
    exact ⟨Or.inr hs, hsR⟩

theorem compatibleUnionComplex_restrict_left_of_disjoint
    (K L : _root_.Geometry.SimplicialComplex ℝ E) (hcross) {R : Set E}
    (hd : Disjoint L.space R) :
    restrictComplex (compatibleUnionComplex K L hcross) R = restrictComplex K R := by
  apply compatibleUnionComplex_restrict_left
  intro s hs hsR
  obtain ⟨x, hx⟩ := L.nonempty_of_mem_faces hs
  exact False.elim (Set.disjoint_left.mp hd (L.subset_space hs hx) (hsR hx))

theorem compatibleUnionComplex_restrict_right_of_disjoint
    (K L : _root_.Geometry.SimplicialComplex ℝ E) (hcross) {R : Set E}
    (hd : Disjoint K.space R) :
    restrictComplex (compatibleUnionComplex K L hcross) R = restrictComplex L R := by
  apply compatibleUnionComplex_restrict_right
  intro s hs hsR
  obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces hs
  exact False.elim (Set.disjoint_left.mp hd (K.subset_space hs hx) (hsR hx))

end RitzMain.Geometry.Collar
