import RitzPk.Completion.HighDim.PacketBoundaryCells
import RitzPk.Completion.HighDim.RelativeCutFaces

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

theorem notched_boundary_comparison_triangulation {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (tests : Finset (Form (Ambient p) × Form (Ambient p))) :
    ∃ B : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      B.space=frontier (rootOpen p M) ∧ B.faces.Finite ∧
      (∀ s ∈ B.faces, ∃ P ∈ notchedBoundaryCells p M,
        convexHull ℝ (s : Set (Ambient p)) ⊆ P) ∧
      (∀ s ∈ B.faces, ∀ q ∈ tests,
        UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) := by
  have hpoly : ∀ P ∈ notchedCapCells p M,
      ∃ W : Finset (Ambient p), convexHull ℝ (W : Set (Ambient p))=P :=
    fun _ hP => notchedCapCells_finite_vertex_hull hp hlarge hP
  have hinter : ∀ P ∈ notchedCapCells p M, ∀ Q ∈ notchedCapCells p M,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) :=
    fun _ hP _ hQ => notchedCapCells_inter_isExposed p M hP hQ
  obtain ⟨B,hspace,hfinite,hsub,_hcell,hsign⟩ :=
    source_comparison_triangulation (notchedBoundaryCells p M)
      (notchedBoundaryCells_finite hp hlarge) (fun _ hP => hP.1.1)
      (fun _ hP => polytopalFaceClosure_finite_vertex_hull hpoly hP.1)
      (fun _ hP _ hQ => polytopalFaceClosure_inter_isExposed hpoly hinter hP.1 hQ.1)
      tests
  exact ⟨B,hspace.trans (sUnion_notchedBoundaryCells hp hlarge),hfinite,hsub,hsign⟩

/-- Extend an already selected complete source boundary through the real
notched cap. Its whole-hull cut-face subordination is proved by the generic
exposed-cut lemma, not demanded as another mesh certificate. -/
theorem extend_notched_cap_source {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (tests : Finset (Form (Ambient p) × Form (Ambient p)))
    (B : _root_.Geometry.SimplicialComplex ℝ (Ambient p))
    (hBspace : B.space=frontier (rootOpen p M)) (hBfinite : B.faces.Finite)
    (hBsub : ∀ s ∈ B.faces, ∃ P ∈ notchedBoundaryCells p M,
      convexHull ℝ (s : Set (Ambient p)) ⊆ P)
    (hBsign : ∀ s ∈ B.faces, ∀ q ∈ tests,
      UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      L.space=closure (rootOpen p M) ∧ L.faces.Finite ∧
      restrictComplex L (frontier (rootOpen p M))=B ∧
      (∀ P ∈ resolvedFaces (notchedCapCells p M) tests, (restrictComplex L P).space=P) ∧
      (∀ s ∈ L.faces, ∃ P ∈ resolvedFaces (notchedCapCells p M) tests,
        convexHull ℝ (s : Set (Ambient p)) ⊆ P) ∧
      (∀ s ∈ L.faces, ∀ q ∈ tests,
        UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) := by
  obtain ⟨L,hspace,hfinite,hpres,hcell,hsub,hsign⟩ :=
    extend_source_through_cuts (notchedCapCells p M) (notchedBoundaryCells p M)
      (notchedCapCells_finite p M)
      (fun _ hP => notchedCapCells_finite_vertex_hull hp hlarge hP)
      (fun _ hP _ hQ => notchedCapCells_inter_isExposed p M hP hQ)
      (fun _ hP => hP.1) tests B
      (hBspace.trans (sUnion_notchedBoundaryCells hp hlarge).symm) hBfinite hBsub hBsign
  refine ⟨L,hspace.trans (sUnion_notchedCapCells hp hlarge),hfinite,?_,hcell,hsub,hsign⟩
  simpa only [sUnion_notchedBoundaryCells hp hlarge] using hpres

/-- A produced complete cap, its one true-boundary source mesh and all
specified affine copies. All small-cell and formula cuts precede the source
choice, and every h uses this same mesh. Copies have their exact transported
boundary mesh, not independently selected triangulations of the same set. -/
theorem notched_cap_common_boundary_and_copies {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (A : Z p) (a₀ r₀ : ℝ)
    (extra : Finset (Form (Ambient p) × Form (Ambient p)))
    {β : Type*} [Fintype β] (F : β → Ambient p →ᵃ[ℝ] Ambient p)
    (hF : ∀ i, Function.Injective (F i))
    (copyTests : β → Finset (Form (Ambient p) × Form (Ambient p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B L : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      B.space=frontier (rootOpen p M) ∧ B.faces.Finite ∧
      L.space=closure (rootOpen p M) ∧ L.faces.Finite ∧
      restrictComplex L (frontier (rootOpen p M))=B ∧
      (∀ s ∈ L.faces, ∀ h : ℝ, ∃ g : Ambient p →ᵃ[ℝ] Ambient p,
        ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
          (x.1,ScaleCompression.phi (ambientRadius p M A a₀ r₀ x.1) h x.2)=g x) ∧
      (∀ s ∈ L.faces, ∀ q ∈ extra,
        UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) ∧
      (∀ s ∈ L.faces, ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
        ∀ y ∈ convexHull ℝ (s : Set (Ambient p)), dist x y < ε) ∧
      ∀ i, let Li := RitzMain.Geometry.simplicialComplexAffineImage L (F i) (hF i)
        let Bi := RitzMain.Geometry.simplicialComplexAffineImage B (F i) (hF i)
        Li.space=F i '' closure (rootOpen p M) ∧
        Bi.space=F i '' frontier (rootOpen p M) ∧
        Li.faces.Finite ∧ Bi.faces.Finite ∧
        restrictComplex Li (F i '' frontier (rootOpen p M))=Bi ∧
        (∀ s ∈ Li.faces, ∀ q ∈ copyTests i,
          UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) := by
  let total := ((compressionTentExpression p M A a₀ r₀).tests ∪ extra) ∪
    pulledBackComparisons F copyTests
  obtain ⟨tests,htests,_hKfinite,_hKspace,_hKne,_hKpoly,_hKinter,_hKclosed,
      _hKsub,_hKsign,hKsmall⟩ :=
    exists_small_resolved_cell_family (notchedCapCells p M)
      (notchedCapCells_finite p M)
      (fun _ hP => notchedCapCells_finite_vertex_hull hp hlarge hP)
      (fun _ hP _ hQ => notchedCapCells_inter_isExposed p M hP hQ) total hε
  obtain ⟨B,hBspace,hBfinite,hBsub,hBsign⟩ :=
    notched_boundary_comparison_triangulation hp hlarge tests
  obtain ⟨L,hLspace,hLfinite,hpres,_hLcell,hLsub,hLsign⟩ :=
    extend_notched_cap_source hp hlarge tests B hBspace hBfinite hBsub hBsign
  have hpull : ∀ s ∈ L.faces, ∀ q ∈ pulledBackComparisons F copyTests,
      UniformComparison (convexHull ℝ (s : Set (Ambient p))) q := by
    intro s hs q hq
    exact hLsign s hs q (htests (Finset.mem_union_right _ hq))
  refine ⟨B,L,hBspace,hBfinite,hLspace,hLfinite,hpres,?_,?_,?_,?_⟩
  · intro s hs h
    apply compression_affine_of_uniform_comparisons p M A a₀ r₀ _ _ h
    intro q hq
    exact hLsign s hs q (htests
      (Finset.mem_union_left _ (Finset.mem_union_left _ hq)))
  · intro s hs q hq
    exact hLsign s hs q (htests
      (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
  · intro s hs x hx y hy
    obtain ⟨P,hP,hsP⟩ := hLsub s hs
    exact hKsmall P hP x (hsP hx) y (hsP hy)
  · intro i
    refine ⟨?_,?_,
      RitzMain.Geometry.simplicialComplexAffineImage_finite_faces L (F i) (hF i) hLfinite,
      RitzMain.Geometry.simplicialComplexAffineImage_finite_faces B (F i) (hF i) hBfinite,
      ?_,?_⟩
    · rw [RitzMain.Geometry.simplicialComplexAffineImage_space,hLspace]
    · rw [RitzMain.Geometry.simplicialComplexAffineImage_space,hBspace]
    · rw [affineImage_restrict,hpres]
    · intro s hs q hq
      obtain ⟨t,ht,rfl⟩ :=
        (RitzMain.Geometry.simplicialComplexAffineImage_mem_faces L (F i) (hF i) s).mp hs
      exact source_comparisons_pushforward F copyTests L hpull i ht hq

end RitzPk.PacketPacking
