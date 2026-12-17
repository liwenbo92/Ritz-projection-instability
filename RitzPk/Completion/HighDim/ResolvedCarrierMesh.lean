import RitzPk.Completion.HighDim.UniformCutSubordination

/-!
# Relative meshes of actual finite-comparison carriers

Inside a given finite convex hull, a set classified by the weak signs of a
finite list is a union of actual exposed arrangement faces. The same is
true of a prescribed subcarrier. Whole uniformly signed boundary simplices
are subordinate by their finite sign representatives. Relative coning then
constructs the extension. The hypotheses classify points and affine signs;
none asserts a mesh or the conclusion of a material producer.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.SourceRelative
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def PreservesComparisons (tests : Finset (Form E × Form E)) (x y : E) : Prop :=
  ∀ q ∈ tests,
    (q.1.eval x ≤ q.2.eval x → q.1.eval y ≤ q.2.eval y) ∧
    (q.2.eval x ≤ q.1.eval x → q.2.eval y ≤ q.1.eval y)

theorem extend_resolved_carrier [FiniteDimensional ℝ E]
    (W : Finset E) (tests : Finset (Form E × Form E)) (A D : Set E)
    (hAQ : A ⊆ convexHull ℝ (W : Set E)) (hDA : D ⊆ A)
    (hAweak : ∀ x ∈ A, ∀ y ∈ convexHull ℝ (W : Set E),
      PreservesComparisons tests x y → y ∈ A)
    (hDweak : ∀ x ∈ D, ∀ y ∈ convexHull ℝ (W : Set E),
      PreservesComparisons tests x y → y ∈ D)
    (B : _root_.Geometry.SimplicialComplex ℝ E)
    (hBspace : B.space=D) (hBfinite : B.faces.Finite)
    (hBsign : ∀ s ∈ B.faces, ∀ q ∈ tests,
      UniformComparison (convexHull ℝ (s : Set E)) q) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space=A ∧ L.faces.Finite ∧ restrictComplex L D=B ∧
      (∀ P ∈ carriedResolvedFaces {convexHull ℝ (W : Set E)} A tests,
        (restrictComplex L P).space=P) ∧
      (∀ s ∈ L.faces,
        ∃ P ∈ carriedResolvedFaces {convexHull ℝ (W : Set E)} A tests,
          convexHull ℝ (s : Set E) ⊆ P) ∧
      (∀ s ∈ L.faces, ∀ q ∈ tests, UniformComparison (convexHull ℝ (s : Set E)) q) := by
  let Q := convexHull ℝ (W : Set E)
  let cuts := cutFamily {Q} (fun q : tests => comparisonLin q.val)
    (fun q : tests => comparisonLevel q.val)
  let K := resolvedFaces {Q} tests
  let C := carriedResolvedFaces {Q} A tests
  let T := carriedResolvedFaces {Q} D tests
  have hcutpoly : ∀ P ∈ cuts, ∃ V : Finset E, convexHull ℝ (V : Set E)=P := by
    intro P hP
    apply cutFamily_finite_vertex_hull (C := {Q}) ?_ hP
    intro R hR
    have hRQ : R=Q := hR
    subst R
    exact ⟨W,rfl⟩
  have hcutinter : ∀ P ∈ cuts, ∀ R ∈ cuts,
      IsExposed ℝ P (P ∩ R) ∧ IsExposed ℝ R (P ∩ R) := by
    intro P hP R hR
    apply cutFamily_inter_isExposed (C := {Q}) ?_ hP hR
    intro U hU V hV
    have hUQ : U=Q := hU
    have hVQ : V=Q := hV
    subst U
    subst V
    simpa only [inter_self] using
      And.intro (IsExposed.refl (𝕜 := ℝ) Q) (IsExposed.refl (𝕜 := ℝ) Q)
  have hKfinite : K.Finite :=
    finite_polytopalFaceClosure (cutFamily_finite {Q} (finite_singleton Q) _ _) hcutpoly
  have hKpoly : ∀ P ∈ K, ∃ V : Finset E, convexHull ℝ (V : Set E)=P :=
    fun _ hP => polytopalFaceClosure_finite_vertex_hull hcutpoly hP
  have hKinter : ∀ P ∈ K, ∀ R ∈ K,
      IsExposed ℝ P (P ∩ R) ∧ IsExposed ℝ R (P ∩ R) :=
    fun _ hP _ hR => polytopalFaceClosure_inter_isExposed hcutpoly hcutinter hP hR
  have hKclosed : ∀ P ∈ K, ∀ R, IsExposed ℝ P R → R.Nonempty → R ∈ K :=
    fun _ hP _ hPR hne => polytopalFaceClosure_closed_under_subfaces hcutpoly hP hPR hne
  have hspace (S : Set E) (hSQ : S ⊆ Q)
      (hweak : ∀ x ∈ S, ∀ y ∈ Q, PreservesComparisons tests x y → y ∈ S) :
      ⋃₀ carriedResolvedFaces {Q} S tests=S := by
    apply Subset.antisymm
    · rintro x ⟨P,hP,hx⟩
      exact hP.2 hx
    · intro x hx
      obtain ⟨G,hG,hxG,hGQ,hcomp⟩ := resolved_face_preserving_weak_comparisons
        {Q} tests (by simp) (hSQ hx)
      refine ⟨G,⟨hG,?_⟩,hxG⟩
      intro y hy
      apply hweak x hx y (hGQ hy)
      intro q hq
      exact ⟨fun h => (hcomp q hq).1 h y hy,fun h => (hcomp q hq).2 h y hy⟩
  have hCspace : ⋃₀ C=A := hspace A hAQ hAweak
  have hTspace : ⋃₀ T=D := hspace D (hDA.trans hAQ) hDweak
  have hBsub : ∀ s ∈ B.faces, ∃ P ∈ T, convexHull ℝ (s : Set E) ⊆ P := by
    intro s hs
    have hsD : convexHull ℝ (s : Set E) ⊆ D := by
      rw [← hBspace]
      exact B.convexHull_subset_space hs
    obtain ⟨x,hx,G,hG,hSG,hGQ,hcomp⟩ := resolved_face_containing_uniform_convex
      {Q} tests (by simp [Q]) (hsD.trans (hDA.trans hAQ))
      (convexHull_nonempty_iff.mpr (B.nonempty_of_mem_faces hs))
      (convex_convexHull ℝ _) (hBsign s hs)
    refine ⟨G,⟨hG,?_⟩,hSG⟩
    intro y hy
    apply hDweak x (hsD hx) y (hGQ hy)
    intro q hq
    exact ⟨fun h => (hcomp q hq).1 h y hy,fun h => (hcomp q hq).2 h y hy⟩
  obtain ⟨L,hLspace,hLfinite,hpres,hcell,hsub⟩ := extend_prescribed_source C T
    (fun _ hP => ⟨hP.1,hP.2.trans hDA⟩)
    (hKfinite.subset (fun _ hP => hP.1)) (fun _ hP => hP.1.1)
    (fun _ hP => hKpoly _ hP.1) (fun _ hP _ hR => hKinter _ hP.1 _ hR.1)
    (fun _ hP _ hPR hne => ⟨hKclosed _ hP.1 _ hPR hne,hPR.subset.trans hP.2⟩)
    (fun _ hP _ hPR hne => ⟨hKclosed _ hP.1 _ hPR hne,hPR.subset.trans hP.2⟩)
    B (hBspace.trans hTspace.symm) hBfinite hBsub
  refine ⟨L,hLspace.trans hCspace,hLfinite,?_,hcell,hsub,?_⟩
  · simpa only [hTspace] using hpres
  · intro s hs q hq
    obtain ⟨P,hP,hsP⟩ := hsub s hs
    exact comparison_mono hsP (resolvedFaces_comparison {Q} tests hP.1 hq)

/-- The complete boundary of a produced finite convex body is itself
triangulated from its actual proper supporting faces. Every whole source
simplex retains its original supporting face for later protected shells. -/
theorem convex_hull_boundary_comparison_triangulation [FiniteDimensional ℝ E]
    (W : Finset E) (h0 : (0 : E) ∈ interior (convexHull ℝ (W : Set E)))
    (tests : Finset (Form E × Form E)) :
    ∃ B : _root_.Geometry.SimplicialComplex ℝ E,
      B.space=frontier (convexHull ℝ (W : Set E)) ∧ B.faces.Finite ∧
      (∀ s ∈ B.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (W : Set E)),
        convexHull ℝ (s : Set E) ⊆ G) ∧
      (∀ s ∈ B.faces, ∀ q ∈ tests, UniformComparison (convexHull ℝ (s : Set E)) q) := by
  have hpoly : ∀ G ∈ properSupportingFaces (convexHull ℝ (W : Set E)),
      ∃ V : Finset E, convexHull ℝ (V : Set E)=G := by
    intro G hG
    refine ⟨W.filter (fun x => x ∈ G),?_⟩
    have hcoe : (W.filter (fun x => x ∈ G) : Set E)=(W : Set E) ∩ G := by
      ext x
      simp
    rw [hcoe]
    exact (exposed_face_eq_convexHull_vertices W hG.2.2).symm
  have hinter : ∀ G ∈ properSupportingFaces (convexHull ℝ (W : Set E)),
      ∀ H ∈ properSupportingFaces (convexHull ℝ (W : Set E)),
      IsExposed ℝ G (G ∩ H) ∧ IsExposed ℝ H (G ∩ H) := by
    intro G hG H hH
    refine ⟨?_,isExposed_inter_restrict hG.2.2 hH.2.2.subset⟩
    simpa only [inter_comm] using isExposed_inter_restrict hH.2.2 hG.2.2.subset
  obtain ⟨B,hspace,hfinite,hsub,_hcell,hsign⟩ :=
    source_comparison_triangulation (properSupportingFaces (convexHull ℝ (W : Set E)))
      (finite_properSupportingFaces W) (fun _ hG => hG.1) hpoly hinter tests
  exact ⟨B,hspace.trans (sUnion_properSupportingFaces_eq_frontier
    (convex_convexHull ℝ _) (W.finite_toSet.isCompact_convexHull ℝ).isClosed h0),
    hfinite,hsub,hsign⟩

end RitzPk.Completion.HighDim.SourceRelative
