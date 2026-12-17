import RitzPk.Completion.HighDim.FinitePolytopeTriangulation
import RitzMain.Geometry.SimplicialComplexAffineTransport

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.SourceRelative
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.PolyhedralNeighborhoods
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same finite set of planes is used on every original cell, including
its lower-dimensional boundary cells.  Only nonempty cuts are retained. -/
def cutFamily {ι : Type*} [Fintype ι] (C : Set (Set E))
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) : Set (Set E) :=
  ⋃ P ∈ C, finiteHyperplaneArrangement P l c

theorem cutFamily_finite {ι : Type*} [Fintype ι] (C : Set (Set E))
    (hC : C.Finite) (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    (cutFamily C l c).Finite :=
  hC.biUnion (fun P _ => finite_finiteHyperplaneArrangement P l c)

theorem cutFamily_original {ι : Type*} [Fintype ι] {C : Set (Set E)}
    {l : ι → E →L[ℝ] ℝ} {c : ι → ℝ} {F : Set E}
    (hF : F ∈ cutFamily C l c) : ∃ P ∈ C, F ⊆ P := by
  obtain ⟨P,hPC,hF⟩ := mem_iUnion₂.mp hF
  obtain ⟨_,σ,rfl⟩ := hF
  exact ⟨P,hPC,hyperplaneSignCell_subset P l c σ⟩

theorem sUnion_cutFamily {ι : Type*} [Fintype ι] (C : Set (Set E))
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    ⋃₀ cutFamily C l c=⋃₀ C := by
  apply Subset.antisymm
  · rintro x ⟨F,hF,hx⟩
    obtain ⟨P,hPC,hFP⟩ := cutFamily_original hF
    exact ⟨P,hPC,hFP hx⟩
  · rintro x ⟨P,hPC,hx⟩
    have hx' : x ∈ ⋃₀ finiteHyperplaneArrangement P l c := by
      rwa [sUnion_finiteHyperplaneArrangement]
    obtain ⟨F,hF,hxF⟩ := hx'
    exact ⟨F,mem_iUnion₂.mpr ⟨P,hPC,hF⟩,hxF⟩

theorem cutFamily_finite_vertex_hull {ι : Type*} [Fintype ι]
    {C : Set (Set E)} (hpoly : ∀ P ∈ C,
      ∃ V : Finset E, convexHull ℝ (V : Set E)=P)
    {l : ι → E →L[ℝ] ℝ} {c : ι → ℝ} {F : Set E}
    (hF : F ∈ cutFamily C l c) :
    ∃ V : Finset E, convexHull ℝ (V : Set E)=F := by
  obtain ⟨P,hPC,hF⟩ := mem_iUnion₂.mp hF
  exact finiteHyperplaneArrangement_finite_vertex_hull (hpoly P hPC) l c hF

/-- Cutting two already incident original cells by the same planes leaves
an exposed intersection.  The proof keeps the original-cell contact and
the possibly opposing sign constraints as separate exposed cuts. -/
theorem signCells_inter_isExposed_left {ι : Type*} [Fintype ι]
    {P Q : Set E} (hPQ : IsExposed ℝ P (P ∩ Q))
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (σ τ : ι → Bool) :
    IsExposed ℝ (hyperplaneSignCell P l c σ)
      (hyperplaneSignCell P l c σ ∩ hyperplaneSignCell Q l c τ) := by
  let S := hyperplaneSignCell P l c σ
  have hSP : S ⊆ P := hyperplaneSignCell_subset P l c σ
  have hQ : IsExposed ℝ S (S ∩ Q) := by
    have h := isExposed_inter_restrict hPQ hSP
    have he : (P ∩ Q) ∩ S=S ∩ Q := by
      ext x
      exact ⟨fun hx => ⟨hx.2,hx.1.2⟩,
        fun hx => ⟨⟨hSP hx.1,hx.2⟩,hx.1⟩⟩
    rwa [he] at h
  have hcuts : ∀ i ∈ (Finset.univ : Finset ι),
      IsExposed ℝ S (S ∩ {x |
        halfspaceSignFunctional (l i) (τ i) x ≤ halfspaceSignLevel (c i) (τ i)}) := by
    intro i _
    exact isExposed_opposite_halfspace_cut S (l i) (c i) (σ i) (τ i)
      (fun _ hx => hx.2 i)
  have hsign := isExposed_finite_halfspace_constraints S Finset.univ
    (fun i => halfspaceSignFunctional (l i) (τ i))
    (fun i => halfspaceSignLevel (c i) (τ i)) hcuts
  have he : (S ∩ Q) ∩ (S ∩ {x | ∀ i ∈ (Finset.univ : Finset ι),
      halfspaceSignFunctional (l i) (τ i) x ≤ halfspaceSignLevel (c i) (τ i)})=
      S ∩ hyperplaneSignCell Q l c τ := by
    ext x
    simp only [hyperplaneSignCell,mem_inter_iff,mem_setOf_eq,
      Finset.mem_univ,forall_const]
    tauto
  exact he ▸ hQ.inter hsign

theorem cutFamily_inter_isExposed {ι : Type*} [Fintype ι]
    {C : Set (Set E)}
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    {l : ι → E →L[ℝ] ℝ} {c : ι → ℝ} {F G : Set E}
    (hF : F ∈ cutFamily C l c) (hG : G ∈ cutFamily C l c) :
    IsExposed ℝ F (F ∩ G) ∧ IsExposed ℝ G (F ∩ G) := by
  obtain ⟨P,hPC,_,σ,rfl⟩ := mem_iUnion₂.mp hF
  obtain ⟨Q,hQC,_,τ,rfl⟩ := mem_iUnion₂.mp hG
  refine ⟨signCells_inter_isExposed_left (hinter P hPC Q hQC).1 l c σ τ,?_⟩
  have hQP : IsExposed ℝ Q (Q ∩ P) := by
    simpa only [inter_comm] using (hinter P hPC Q hQC).2
  simpa only [inter_comm] using signCells_inter_isExposed_left hQP l c τ σ

theorem cutFamily_comparison (C : Set (Set E))
    (tests : Finset (Form E × Form E)) {F : Set E}
    (hF : F ∈ cutFamily C (fun q : tests => comparisonLin q.val)
      (fun q : tests => comparisonLevel q.val))
    {q : Form E × Form E} (hq : q ∈ tests) : UniformComparison F q := by
  obtain ⟨P,_,_,σ,rfl⟩ := mem_iUnion₂.mp hF
  let i : tests := ⟨q,hq⟩
  cases hi : σ i with
  | true =>
      left
      intro x hx
      apply (comparison_le q x).mp
      have hx' := ((mem_hyperplaneSignCell P _ _ σ x).mp hx).2 i
      simpa only [hi,ite_true] using hx'
  | false =>
      right
      intro x hx
      apply (comparison_ge q x).mp
      have hx' := ((mem_hyperplaneSignCell P _ _ σ x).mp hx).2 i
      simpa only [hi,Bool.false_eq_true,ite_false] using hx'

theorem comparison_mono {P Q : Set E} {q : Form E × Form E}
    (hPQ : P ⊆ Q) (h : UniformComparison Q q) : UniformComparison P q := by
  rcases h with h | h
  · exact Or.inl (fun x hx => h x (hPQ hx))
  · exact Or.inr (fun x hx => h x (hPQ hx))

/-- The produced source triangulation resolves all comparisons on whole
simplex hulls, covers the exact nonconvex source carrier, and refines each
original source cell.  Ordinary ambient interior is not required. -/
theorem source_comparison_triangulation [FiniteDimensional ℝ E]
    (C : Set (Set E)) (hC : C.Finite) (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E)=P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (tests : Finset (Form E × Form E)) :
    ∃ B : _root_.Geometry.SimplicialComplex ℝ E,
      B.space=⋃₀ C ∧ B.faces.Finite ∧
      (∀ s ∈ B.faces, ∃ P ∈ C, convexHull ℝ (s : Set E) ⊆ P) ∧
      (∀ P ∈ C, (restrictComplex B P).space=P) ∧
      (∀ s ∈ B.faces, ∀ q ∈ tests,
        UniformComparison (convexHull ℝ (s : Set E)) q) := by
  let l : tests → E →L[ℝ] ℝ := fun q => comparisonLin q.val
  let c : tests → ℝ := fun q => comparisonLevel q.val
  let D := cutFamily C l c
  have hDne : ∀ F ∈ D, F.Nonempty := by
    intro F hF
    obtain ⟨P,_,hFP⟩ := mem_iUnion₂.mp hF
    exact hFP.1
  obtain ⟨B,hBspace,hBfinite,_hBcell,hBsub⟩ :=
    exists_arrangement_triangulation D (cutFamily_finite C hC l c) hDne
      (fun _ hF => cutFamily_finite_vertex_hull hpoly hF)
      (fun _ hF _ hG => cutFamily_inter_isExposed hinter hF hG)
  have hsub : ∀ s ∈ B.faces, ∃ P ∈ C, convexHull ℝ (s : Set E) ⊆ P := by
    intro s hs
    obtain ⟨F,hFD,hsF⟩ := hBsub s hs
    obtain ⟨P,hPC,hFP⟩ := cutFamily_original hFD
    exact ⟨P,hPC,hsF.trans hFP⟩
  have hspace : B.space=⋃₀ C := hBspace.trans (sUnion_cutFamily C l c)
  refine ⟨B,hspace,hBfinite,hsub,?_,?_⟩
  · intro P hPC
    have hconv : ∀ Q ∈ C, Convex ℝ Q := by
      intro Q hQC
      obtain ⟨V,rfl⟩ := hpoly Q hQC
      exact convex_convexHull ℝ _
    rw [restrictComplex_space_of_cell_subordination B hconv hinter
      (fun s hs => by
        obtain ⟨Q,hQC,hsQ⟩ := hsub s hs
        exact ⟨Q,hQC,(subset_convexHull ℝ _).trans hsQ⟩) hPC,hspace]
    exact inter_eq_right.mpr (subset_sUnion_of_mem hPC)
  · intro s hs q hq
    obtain ⟨F,hFD,hsF⟩ := hBsub s hs
    obtain ⟨P,_,_,σ,rfl⟩ := mem_iUnion₂.mp hFD
    let i : tests := ⟨q,hq⟩
    cases hi : σ i with
    | true =>
        left
        intro x hx
        apply (comparison_le q x).mp
        have hx' := ((mem_hyperplaneSignCell P l c σ x).mp (hsF hx)).2 i
        simpa only [hi,ite_true] using hx'
    | false =>
        right
        intro x hx
        apply (comparison_ge q x).mp
        have hx' := ((mem_hyperplaneSignCell P l c σ x).mp (hsF hx)).2 i
        simpa only [hi,Bool.false_eq_true,ite_false] using hx'

/-- Relative coning extends the already chosen source triangulation
without changing it.  Whole-hull subordination, rather than vertex-only
selection for a nonconvex union, is retained in the output. -/
theorem extend_prescribed_source [FiniteDimensional ℝ E]
    (C D : Set (Set E)) (hDC : D ⊆ C) (hC : C.Finite)
    (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E)=P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    (hDclosed : ∀ P ∈ D, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ D)
    (B : _root_.Geometry.SimplicialComplex ℝ E)
    (hBspace : B.space=⋃₀ D) (hBfinite : B.faces.Finite)
    (hBsub : ∀ s ∈ B.faces, ∃ P ∈ D, convexHull ℝ (s : Set E) ⊆ P) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space=⋃₀ C ∧ L.faces.Finite ∧ restrictComplex L (⋃₀ D)=B ∧
      (∀ P ∈ C, (restrictComplex L P).space=P) ∧
      (∀ s ∈ L.faces, ∃ P ∈ C, convexHull ℝ (s : Set E) ⊆ P) := by
  obtain ⟨L,hspace,hfinite,hpres,hcell,hsub⟩ :=
    exists_prescribed_polytopal_triangulation C D hDC hne hpoly hinter hclosed
      hDclosed B hBspace hBfinite (fun s hs => by
        obtain ⟨P,hPD,hsP⟩ := hBsub s hs
        exact ⟨P,hPD,(subset_convexHull ℝ _).trans hsP⟩) hC
  refine ⟨L,hspace,hfinite,hpres,hcell,?_⟩
  intro s hs
  obtain ⟨P,hPC,hsP⟩ := hsub s hs
  obtain ⟨V,hV⟩ := hpoly P hPC
  exact ⟨P,hPC,convexHull_min hsP (by rw [← hV]; exact convex_convexHull ℝ _)⟩

/-- Literal affine pullback, including the affine constant. -/
def pullbackForm [FiniteDimensional ℝ E] (F : E →ᵃ[ℝ] E) (q : Form E) : Form E :=
  ⟨q.lin.comp F.linear.toContinuousLinearMap,q.lin (F 0)+q.c⟩

theorem pullbackForm_eval [FiniteDimensional ℝ E] (F : E →ᵃ[ℝ] E)
    (q : Form E) (x : E) : (pullbackForm F q).eval x=q.eval (F x) := by
  have hF : F x=F.linear x+F 0 := congrFun F.decomp x
  change q.lin (F.linear x)+(q.lin (F 0)+q.c)=q.lin (F x)+q.c
  rw [hF,map_add]
  ring

def pullbackComparison [FiniteDimensional ℝ E] (F : E →ᵃ[ℝ] E)
    (q : Form E × Form E) : Form E × Form E :=
  (pullbackForm F q.1,pullbackForm F q.2)

theorem comparison_image [FiniteDimensional ℝ E] (F : E →ᵃ[ℝ] E)
    (S : Set E) (q : Form E × Form E)
    (h : UniformComparison S (pullbackComparison F q)) :
    UniformComparison (F '' S) q := by
  rcases h with h | h
  · left
    rintro _ ⟨x,hx,rfl⟩
    simpa only [pullbackComparison,pullbackForm_eval] using h x hx
  · right
    rintro _ ⟨x,hx,rfl⟩
    simpa only [pullbackComparison,pullbackForm_eval] using h x hx

/-- One finite source list contains every requested child/cap/collar
comparison pulled back by its specified affine map. -/
def pulledBackComparisons [FiniteDimensional ℝ E] {β : Type*} [Fintype β]
    (F : β → E →ᵃ[ℝ] E) (tests : β → Finset (Form E × Form E)) :
    Finset (Form E × Form E) :=
  Finset.univ.biUnion (fun i => (tests i).image (pullbackComparison (F i)))

theorem source_comparisons_pushforward [FiniteDimensional ℝ E]
    {β : Type*} [Fintype β] (F : β → E →ᵃ[ℝ] E)
    (tests : β → Finset (Form E × Form E))
    (B : _root_.Geometry.SimplicialComplex ℝ E)
    (hB : ∀ s ∈ B.faces, ∀ q ∈ pulledBackComparisons F tests,
      UniformComparison (convexHull ℝ (s : Set E)) q)
    (i : β) {s : Finset E} (hs : s ∈ B.faces)
    {q : Form E × Form E} (hq : q ∈ tests i) :
    UniformComparison (convexHull ℝ ((s.image (F i)) : Set E)) q := by
  have hp : pullbackComparison (F i) q ∈ pulledBackComparisons F tests :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨q,hq,rfl⟩⟩
  have h := comparison_image (F i) (convexHull ℝ (s : Set E)) q (hB s hs _ hp)
  have he : convexHull ℝ ((s.image (F i)) : Set E)=
      F i '' convexHull ℝ (s : Set E) := by
    rw [Finset.coe_image,← (F i).image_convexHull]
  rw [he]
  exact h

/-- Actual production of one source mesh and all of its specified copies.
Every copied whole face resolves its requested comparisons, even though
the comparisons on different copies need not be the same. -/
theorem source_mesh_and_copies [FiniteDimensional ℝ E]
    (C : Set (Set E)) (hC : C.Finite) (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E)=P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    {β : Type*} [Fintype β] (F : β → E →ᵃ[ℝ] E)
    (hF : ∀ i, Function.Injective (F i))
    (tests : β → Finset (Form E × Form E)) :
    ∃ B : _root_.Geometry.SimplicialComplex ℝ E,
      B.space=⋃₀ C ∧ B.faces.Finite ∧
      (∀ s ∈ B.faces, ∃ P ∈ C, convexHull ℝ (s : Set E) ⊆ P) ∧
      (∀ P ∈ C, (restrictComplex B P).space=P) ∧
      ∀ i, let Bi := RitzMain.Geometry.simplicialComplexAffineImage B (F i) (hF i)
        Bi.space=F i '' (⋃₀ C) ∧ Bi.faces.Finite ∧
        ∀ s ∈ Bi.faces, ∀ q ∈ tests i, UniformComparison (convexHull ℝ (s : Set E)) q := by
  obtain ⟨B,hspace,hfinite,hsub,hcell,hsign⟩ :=
    source_comparison_triangulation C hC hne hpoly hinter (pulledBackComparisons F tests)
  refine ⟨B,hspace,hfinite,hsub,hcell,?_⟩
  intro i
  refine ⟨?_,RitzMain.Geometry.simplicialComplexAffineImage_finite_faces B (F i) (hF i) hfinite,?_⟩
  · rw [RitzMain.Geometry.simplicialComplexAffineImage_space,hspace]
  · intro s hs q hq
    obtain ⟨t,ht,rfl⟩ :=
      (RitzMain.Geometry.simplicialComplexAffineImage_mem_faces B (F i) (hF i) s).mp hs
    exact source_comparisons_pushforward F tests B hsign i ht hq

end RitzPk.Completion.HighDim.SourceRelative
