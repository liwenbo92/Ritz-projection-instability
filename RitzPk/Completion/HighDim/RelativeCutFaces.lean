import RitzPk.Completion.HighDim.SourceRelativeTriangulation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.SourceRelative
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutFamily_mono {ι : Type*} [Fintype ι] {C D : Set (Set E)}
    (hCD : C ⊆ D) (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    cutFamily C l c ⊆ cutFamily D l c := by
  intro G hG
  obtain ⟨P,hP,hGP⟩ := mem_iUnion₂.mp hG
  exact mem_iUnion₂.mpr ⟨P,hCD hP,hGP⟩

theorem signCell_mono_base {ι : Type*} [Fintype ι] {P Q : Set E}
    (hPQ : P ⊆ Q) (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (σ : ι → Bool) :
    hyperplaneSignCell P l c σ ⊆ hyperplaneSignCell Q l c σ := by
  intro x hx
  exact ⟨hPQ hx.1,hx.2⟩

/-- Exposure is retained after imposing the same closed sign constraints
on the original cell and its prescribed boundary face. -/
theorem exposed_face_signCell {ι : Type*} [Fintype ι] {P F : Set E}
    (hPF : IsExposed ℝ P F) (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ)
    (σ : ι → Bool) :
    IsExposed ℝ (hyperplaneSignCell P l c σ) (hyperplaneSignCell F l c σ) := by
  have h := isExposed_inter_restrict hPF (hyperplaneSignCell_subset P l c σ)
  have he : F ∩ hyperplaneSignCell P l c σ=hyperplaneSignCell F l c σ := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1,hx.2.2⟩
    · exact fun hx => ⟨hx.1,hPF.subset hx.1,hx.2⟩
  rwa [he] at h

/-- All nonempty cuts of original exposed faces occur among the actual
exposed faces of cut volume cells. This is stronger than carrier coverage. -/
theorem cutFaceClosure_subset {ι : Type*} [Fintype ι]
    (C : Set (Set E)) (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    cutFamily (polytopalFaceClosure C) l c ⊆ polytopalFaceClosure (cutFamily C l c) := by
  intro G hG
  obtain ⟨F,hF,hG⟩ := mem_iUnion₂.mp hG
  obtain ⟨hGne,σ,rfl⟩ := hG
  obtain ⟨_hFne,P,hPC,hPF⟩ := hF
  have hsub := signCell_mono_base hPF.subset l c σ
  exact ⟨hGne,hyperplaneSignCell P l c σ,
    mem_iUnion₂.mpr ⟨P,hPC,⟨hGne.mono hsub,σ,rfl⟩⟩,
    exposed_face_signCell hPF l c σ⟩

def resolvedFaces (C : Set (Set E)) (tests : Finset (Form E × Form E)) : Set (Set E) :=
  polytopalFaceClosure (cutFamily C (fun q : tests => comparisonLin q.val)
    (fun q : tests => comparisonLevel q.val))

def carriedResolvedFaces (C : Set (Set E)) (A : Set E)
    (tests : Finset (Form E × Form E)) : Set (Set E) :=
  {P | P ∈ resolvedFaces C tests ∧ P ⊆ A}

/-- Choose one sign on each entire set, including the case where the set
lies in a comparison hyperplane. No sign is chosen separately per vertex. -/
theorem uniform_comparisons_subset_signCell (tests : Finset (Form E × Form E))
    {S P : Set E} (hSP : S ⊆ P)
    (hsign : ∀ q ∈ tests, UniformComparison S q) :
    ∃ σ : tests → Bool, S ⊆ hyperplaneSignCell P
      (fun q : tests => comparisonLin q.val) (fun q : tests => comparisonLevel q.val) σ := by
  let σ : tests → Bool := fun q =>
    if ∀ x ∈ S, q.val.1.eval x ≤ q.val.2.eval x then true else false
  refine ⟨σ,?_⟩
  intro x hx
  apply (mem_hyperplaneSignCell _ _ _ _ x).mpr
  refine ⟨hSP hx,?_⟩
  intro q
  by_cases hq : ∀ y ∈ S, q.val.1.eval y ≤ q.val.2.eval y
  · simpa only [σ,if_pos hq,ite_true] using (comparison_le q.val x).mpr (hq x hx)
  · have hge := (hsign q.val q.property).resolve_left hq
    simpa only [σ,if_neg hq,Bool.false_eq_true,ite_false] using
      (comparison_ge q.val x).mpr (hge x hx)

theorem uniform_subset_resolved_face (tests : Finset (Form E × Form E))
    {C : Set (Set E)} {S P : Set E} (hSne : S.Nonempty)
    (hP : P ∈ polytopalFaceClosure C) (hSP : S ⊆ P)
    (hsign : ∀ q ∈ tests, UniformComparison S q) :
    ∃ G ∈ resolvedFaces C tests, S ⊆ G ∧ G ⊆ P := by
  obtain ⟨σ,hσ⟩ := uniform_comparisons_subset_signCell tests hSP hsign
  refine ⟨hyperplaneSignCell P _ _ σ,?_,hσ,hyperplaneSignCell_subset _ _ _ _⟩
  exact cutFaceClosure_subset C _ _
    (mem_iUnion₂.mpr ⟨P,hP,⟨hSne.mono hσ,σ,rfl⟩⟩)

/-- The actual resolved faces contained in the prescribed carrier still
cover that carrier exactly. The carrier is not replaced by its convex hull. -/
theorem carriedResolvedFaces_space (C D : Set (Set E))
    (hD : D ⊆ polytopalFaceClosure C) (tests : Finset (Form E × Form E)) :
    ⋃₀ carriedResolvedFaces C (⋃₀ D) tests=⋃₀ D := by
  apply Subset.antisymm
  · rintro x ⟨P,hP,hx⟩
    exact hP.2 hx
  · intro x hx
    have hxcut : x ∈ ⋃₀ cutFamily D (fun q : tests => comparisonLin q.val)
        (fun q : tests => comparisonLevel q.val) := by
      rwa [sUnion_cutFamily]
    obtain ⟨G,hG,hxG⟩ := hxcut
    obtain ⟨P,hPD,hGP⟩ := cutFamily_original hG
    refine ⟨G,⟨?_,hGP.trans (subset_sUnion_of_mem hPD)⟩,hxG⟩
    exact cutFaceClosure_subset C _ _ (cutFamily_mono hD _ _ hG)

theorem source_subordinate_carriedResolvedFaces
    (C D : Set (Set E)) (hD : D ⊆ polytopalFaceClosure C)
    (tests : Finset (Form E × Form E))
    (B : _root_.Geometry.SimplicialComplex ℝ E)
    (hBsub : ∀ s ∈ B.faces, ∃ P ∈ D, convexHull ℝ (s : Set E) ⊆ P)
    (hBsign : ∀ s ∈ B.faces, ∀ q ∈ tests,
      UniformComparison (convexHull ℝ (s : Set E)) q) :
    ∀ s ∈ B.faces, ∃ P ∈ carriedResolvedFaces C (⋃₀ D) tests,
      convexHull ℝ (s : Set E) ⊆ P := by
  intro s hs
  obtain ⟨P,hPD,hsP⟩ := hBsub s hs
  obtain ⟨G,hG,hsG,hGP⟩ := uniform_subset_resolved_face tests
    (convexHull_nonempty_iff.mpr (B.nonempty_of_mem_faces hs))
    (hD hPD) hsP (hBsign s hs)
  exact ⟨G,⟨hG,hGP.trans (subset_sUnion_of_mem hPD)⟩,hsG⟩

theorem resolvedFaces_comparison (C : Set (Set E))
    (tests : Finset (Form E × Form E)) {P : Set E} (hP : P ∈ resolvedFaces C tests)
    {q : Form E × Form E} (hq : q ∈ tests) : UniformComparison P q := by
  obtain ⟨G,hG,hPG⟩ := polytopalFaceClosure_subset_original hP
  exact comparison_mono hPG (cutFamily_comparison C tests hG hq)

/-- The boundary fitting premise consists of the one actual source mesh,
its original face containment and its resolved comparisons. Subordination
to the cut volume family and all relative-coning premises are proved here. -/
theorem extend_source_through_cuts [FiniteDimensional ℝ E]
    (C D : Set (Set E)) (hC : C.Finite)
    (hpoly : ∀ P ∈ C, ∃ W : Finset E, convexHull ℝ (W : Set E)=P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hD : D ⊆ polytopalFaceClosure C) (tests : Finset (Form E × Form E))
    (B : _root_.Geometry.SimplicialComplex ℝ E)
    (hBspace : B.space=⋃₀ D) (hBfinite : B.faces.Finite)
    (hBsub : ∀ s ∈ B.faces, ∃ P ∈ D, convexHull ℝ (s : Set E) ⊆ P)
    (hBsign : ∀ s ∈ B.faces, ∀ q ∈ tests,
      UniformComparison (convexHull ℝ (s : Set E)) q) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space=⋃₀ C ∧ L.faces.Finite ∧ restrictComplex L (⋃₀ D)=B ∧
      (∀ P ∈ resolvedFaces C tests, (restrictComplex L P).space=P) ∧
      (∀ s ∈ L.faces, ∃ P ∈ resolvedFaces C tests,
        convexHull ℝ (s : Set E) ⊆ P) ∧
      (∀ s ∈ L.faces, ∀ q ∈ tests,
        UniformComparison (convexHull ℝ (s : Set E)) q) := by
  let A := cutFamily C (fun q : tests => comparisonLin q.val)
    (fun q : tests => comparisonLevel q.val)
  let K := resolvedFaces C tests
  let T := carriedResolvedFaces C (⋃₀ D) tests
  have hApoly : ∀ P ∈ A, ∃ W : Finset E, convexHull ℝ (W : Set E)=P :=
    fun _ hP => cutFamily_finite_vertex_hull hpoly hP
  have hAinter : ∀ P ∈ A, ∀ Q ∈ A,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) :=
    fun _ hP _ hQ => cutFamily_inter_isExposed hinter hP hQ
  have hKclosed : ∀ P ∈ K, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ K :=
    fun _ hP _ hPF hFne => polytopalFaceClosure_closed_under_subfaces hApoly hP hPF hFne
  have hTspace : ⋃₀ T=⋃₀ D := carriedResolvedFaces_space C D hD tests
  obtain ⟨L,hspace,hfinite,hpres,hcell,hsub⟩ :=
    extend_prescribed_source K T (fun _ hP => hP.1)
      (finite_polytopalFaceClosure (cutFamily_finite C hC _ _) hApoly)
      (fun _ hP => hP.1)
      (fun _ hP => polytopalFaceClosure_finite_vertex_hull hApoly hP)
      (fun _ hP _ hQ => polytopalFaceClosure_inter_isExposed hApoly hAinter hP hQ)
      hKclosed
      (fun _ hP _ hPF hFne => ⟨hKclosed _ hP.1 _ hPF hFne,hPF.subset.trans hP.2⟩)
      B (hBspace.trans hTspace.symm) hBfinite
      (source_subordinate_carriedResolvedFaces C D hD tests B hBsub hBsign)
  have hKspace : ⋃₀ K=⋃₀ C :=
    (sUnion_polytopalFaceClosure A).trans (sUnion_cutFamily C _ _)
  refine ⟨L,hspace.trans hKspace,hfinite,?_,hcell,hsub,?_⟩
  · simpa only [hTspace] using hpres
  · intro s hs q hq
    obtain ⟨P,hP,hsP⟩ := hsub s hs
    exact comparison_mono hsP (resolvedFaces_comparison C tests hP hq)

/-- Literal restriction commutes with a specified injective affine image.
It consequently transports the already proved preservation of the common
source boundary, rather than selecting a new boundary mesh on each copy. -/
theorem affineImage_restrict (B : _root_.Geometry.SimplicialComplex ℝ E)
    (F : E →ᵃ[ℝ] E) (hF : Function.Injective F) (A : Set E) :
    restrictComplex (RitzMain.Geometry.simplicialComplexAffineImage B F hF) (F '' A)=
      RitzMain.Geometry.simplicialComplexAffineImage (restrictComplex B A) F hF := by
  ext s
  constructor
  · rintro ⟨hs,hsub⟩
    obtain ⟨t,ht,rfl⟩ :=
      (RitzMain.Geometry.simplicialComplexAffineImage_mem_faces B F hF s).mp hs
    apply (RitzMain.Geometry.simplicialComplexAffineImage_mem_faces (restrictComplex B A)
      F hF (t.image F)).mpr
    refine ⟨t,⟨ht,?_⟩,rfl⟩
    intro x hx
    obtain ⟨y,hy,he⟩ := hsub (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    exact hF he ▸ hy
  · intro hs
    obtain ⟨t,ht,rfl⟩ :=
      (RitzMain.Geometry.simplicialComplexAffineImage_mem_faces (restrictComplex B A)
        F hF s).mp hs
    refine ⟨RitzMain.Geometry.simplicialComplexAffineImage_image_face B F hF ht.1,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x,ht.2 hx,rfl⟩

end RitzPk.Completion.HighDim.SourceRelative
