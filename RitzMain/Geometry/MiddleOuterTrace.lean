import RitzMain.Geometry.ExposedComplexGluing

/-!
Actual outer-boundary traces through original proper supporting faces.
The face predicate retains only simplices contained in one such face; it
does not take the induced vertex restriction to the whole nonconvex frontier.
The complex fields are inherited from the given middle complex. Supporting
face cuts prove coverage, and every original-face restriction is retained
literally for subsequent buffer gluing.
-/

set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def properBoundaryTrace (P : Set E) (M : _root_.Geometry.SimplicialComplex ℝ E) :
    _root_.Geometry.SimplicialComplex ℝ E := by
  refine {
    faces := {s | s ∈ M.faces ∧ ∃ G ∈ properSupportingFaces P, (s : Set E) ⊆ G}
    isRelLowerSet_faces := ?_
    indep := fun hs => M.indep hs.1
    inter_subset_convexHull := fun hs ht => M.inter_subset_convexHull hs.1 ht.1 }
  rintro s ⟨hs, G, hG, hsG⟩
  refine ⟨M.nonempty_of_mem_faces hs, ?_⟩
  intro t hts htne
  exact ⟨M.down_closed hs hts htne, G, hG, fun _ hx => hsG (hts hx)⟩

theorem properBoundaryTrace_mem_faces (P : Set E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) (s : Finset E) :
    s ∈ (properBoundaryTrace P M).faces ↔
      s ∈ M.faces ∧ ∃ G ∈ properSupportingFaces P, (s : Set E) ⊆ G := Iff.rfl

theorem properBoundaryTrace_le (P : Set E) (M : _root_.Geometry.SimplicialComplex ℝ E) :
    properBoundaryTrace P M ≤ M := fun _ hs => hs.1

theorem properBoundaryTrace_finite_faces (P : Set E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : M.faces.Finite) :
    (properBoundaryTrace P M).faces.Finite := hfinite.subset (fun _ hs => hs.1)

theorem properBoundaryTrace_faces_subordinate (P : Set E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ (properBoundaryTrace P M).faces) :
    ∃ G ∈ properSupportingFaces P, (s : Set E) ⊆ G := hs.2

theorem properBoundaryTrace_space_subset_frontier (P : Set E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) (hP : Convex ℝ P) :
    (properBoundaryTrace P M).space ⊆ frontier P := by
  intro x hx
  obtain ⟨s, ⟨_hsM, G, hG, hsG⟩, hxs⟩ :=
    _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact proper_exposed_subset_frontier hG.2.2 hG.2.1
    (convexHull_min hsG (hG.2.2.convex hP) hxs)

/-- Exact boundary coverage is obtained from actual supporting faces and
their cuts through the simplices of M. -/
theorem properBoundaryTrace_space (P : Set E) (M : _root_.Geometry.SimplicialComplex ℝ E)
    (hP : Convex ℝ P) (hclosed : IsClosed P) (h0 : (0 : E) ∈ interior P)
    (hMP : M.space ⊆ P) (hcover : frontier P ⊆ M.space) :
    (properBoundaryTrace P M).space = frontier P := by
  apply Subset.antisymm (properBoundaryTrace_space_subset_frontier P M hP)
  intro x hx
  obtain ⟨G, hG, hxG⟩ := exists_proper_supporting_face_of_mem_frontier hP hclosed h0 hx
  have hxcut : x ∈ (restrictComplex M G).space := by
    rw [restrictComplex_space_of_isExposed M hG.2.2 hMP]
    exact ⟨hcover hx, hxG⟩
  obtain ⟨s, ⟨hsM, hsG⟩, hxs⟩ :=
    _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxcut
  exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
    ⟨s, ⟨hsM, G, hG, hsG⟩, hxs⟩

/-- Every original proper-face restriction is retained literally. -/
theorem properBoundaryTrace_restrict_face (P : Set E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) {G : Set E}
    (hG : G ∈ properSupportingFaces P) :
    restrictComplex (properBoundaryTrace P M) G = restrictComplex M G := by
  ext s
  constructor
  · rintro ⟨hs, hsG⟩
    exact ⟨hs.1, hsG⟩
  · rintro ⟨hs, hsG⟩
    exact ⟨⟨hs, G, hG, hsG⟩, hsG⟩

theorem properBoundaryTrace_restrict_subset_face (P : Set E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) {G S : Set E}
    (hG : G ∈ properSupportingFaces P) (hSG : S ⊆ G) :
    restrictComplex (properBoundaryTrace P M) S = restrictComplex M S := by
  ext s
  constructor
  · rintro ⟨hs, hsS⟩
    exact ⟨hs.1, hsS⟩
  · rintro ⟨hs, hsS⟩
    exact ⟨⟨hs, G, hG, hsS.trans hSG⟩, hsS⟩

theorem properBoundaryTrace_restrict_face_space (P : Set E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) (hMP : M.space ⊆ P) {G : Set E}
    (hG : G ∈ properSupportingFaces P) :
    (restrictComplex (properBoundaryTrace P M) G).space = M.space ∩ G := by
  rw [properBoundaryTrace_restrict_face P M hG]
  exact restrictComplex_space_of_isExposed M hG.2.2 hMP

/-- Original supporting faces cut each actual simplex in the hull of its
own vertices in that face; this also applies to the retained trace faces. -/
theorem properBoundaryTrace_original_face_cut (P : Set E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) (hMP : M.space ⊆ P)
    {G : Set E} (hG : G ∈ properSupportingFaces P) {s : Finset E} (hs : s ∈ M.faces) :
    convexHull ℝ (s : Set E) ∩ G = convexHull ℝ ((s : Set E) ∩ G) :=
  convexHull_inter_isExposed hG.2.2
    ((_root_.Geometry.SimplicialComplex.convexHull_subset_space hs).trans hMP)

/-- Vertex equality is valid although the corresponding induced-frontier
face restriction need not be the geometric boundary trace. -/
theorem properBoundaryTrace_vertices (P : Set E) (M : _root_.Geometry.SimplicialComplex ℝ E)
    (hP : Convex ℝ P) (hclosed : IsClosed P) (h0 : (0 : E) ∈ interior P) :
    (properBoundaryTrace P M).vertices = M.vertices ∩ frontier P := by
  ext x
  change (({x} : Finset E) ∈ (properBoundaryTrace P M).faces) ↔
    (({x} : Finset E) ∈ M.faces ∧ x ∈ frontier P)
  constructor
  · rintro ⟨hxM, G, hG, hxG⟩
    exact ⟨hxM, proper_exposed_subset_frontier hG.2.2 hG.2.1
      (hxG (Finset.mem_singleton_self x))⟩
  · rintro ⟨hxM, hxbd⟩
    obtain ⟨G, hG, hxG⟩ := exists_proper_supporting_face_of_mem_frontier hP hclosed h0 hxbd
    refine ⟨hxM, G, hG, ?_⟩
    simpa only [Finset.coe_singleton, singleton_subset_iff] using hxG

def middleOuterTrace (W : Finset E) (M : _root_.Geometry.SimplicialComplex ℝ E) :
    _root_.Geometry.SimplicialComplex ℝ E := properBoundaryTrace (convexHull ℝ (W : Set E)) M

theorem middleOuterTrace_le (W : Finset E) (M : _root_.Geometry.SimplicialComplex ℝ E) :
    middleOuterTrace W M ≤ M := properBoundaryTrace_le _ M

theorem middleOuterTrace_finite_faces (W : Finset E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : M.faces.Finite) :
    (middleOuterTrace W M).faces.Finite := properBoundaryTrace_finite_faces _ M hfinite

theorem middleOuterTrace_faces_subordinate (W : Finset E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ (middleOuterTrace W M).faces) :
    ∃ G ∈ properSupportingFaces (convexHull ℝ (W : Set E)), (s : Set E) ⊆ G := hs.2

theorem middleOuterTrace_restrict_face (W : Finset E)
    (M : _root_.Geometry.SimplicialComplex ℝ E) {G : Set E}
    (hG : G ∈ properSupportingFaces (convexHull ℝ (W : Set E))) :
    restrictComplex (middleOuterTrace W M) G = restrictComplex M G :=
  properBoundaryTrace_restrict_face _ M hG

/-- Strict geometric nesting makes the original outer frontier part of the
actual middle space. Its trace is then constructed, rather than supplied. -/
theorem middleOuterTrace_space (W : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (W : Set E)))
    (M : _root_.Geometry.SimplicialComplex ℝ E) {A : Set E}
    (hspace : M.space = convexHull ℝ (W : Set E) \ interior A)
    (hA : A ⊆ interior (convexHull ℝ (W : Set E))) :
    (middleOuterTrace W M).space = frontier (convexHull ℝ (W : Set E)) := by
  have hclosed := (W.finite_toSet.isCompact_convexHull ℝ).isClosed
  apply properBoundaryTrace_space _ M (convex_convexHull ℝ _) hclosed h0
  · rw [hspace]
    exact sdiff_subset
  · intro x hx
    rw [hspace]
    refine ⟨?_, fun hxi => hx.2 (hA (interior_subset hxi))⟩
    simpa only [hclosed.closure_eq] using hx.1

end
end RitzMain.Geometry.Collar
