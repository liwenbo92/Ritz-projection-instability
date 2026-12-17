import RitzPk.Completion.HighDim.PacketInnerCollarDomain
import RitzPk.Completion.HighDim.PacketBoundaryCopies
import RitzPk.Completion.HighDim.ResolvedCarrierMesh

/-!
# A constructed complete inner collar preserving the source root mesh

The larger convex envelope, its actual support planes, the extra and
compression cuts, small-cell cuts and its complete outer interface mesh
are chosen before the source root mesh. Any source resolving this finite
list then extends through the actual inner collar, preserving the entire
root and outer interfaces literally. The outer interface retains original
proper supporting-face subordination for a later protected outer shell.
No collar mesh, source-to-collar match or material certificate is assumed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

theorem prepared_packet_inner_collar {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (A : Z p) (a₀ r₀ : ℝ)
    (extra : Finset (Form (Ambient p) × Form (Ambient p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tests : Finset (Form (Ambient p) × Form (Ambient p)),
    ∃ O : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      O.space=frontier (innerCollarOuter p M) ∧ O.faces.Finite ∧
      (∀ s ∈ O.faces, ∃ G ∈ properSupportingFaces (innerCollarOuter p M),
        convexHull ℝ (s : Set (Ambient p)) ⊆ G) ∧ extra ⊆ tests ∧
      ∀ B : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
        B.space=frontier (rootOpen p M) → B.faces.Finite →
        (∀ s ∈ B.faces, ∀ q ∈ tests,
          UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) →
        ∃ L : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
          L.space=closure (packetInnerCollar p M) ∧ L.faces.Finite ∧
          restrictComplex L (frontier (rootOpen p M))=B ∧
          restrictComplex L (frontier (innerCollarOuter p M))=O ∧
          (∀ s ∈ L.faces, ∀ h : ℝ, ∃ g : Ambient p →ᵃ[ℝ] Ambient p,
            ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
              (x.1,ScaleCompression.phi (ambientRadius p M A a₀ r₀ x.1) h x.2)=g x) ∧
          (∀ s ∈ L.faces, ∀ q ∈ extra,
            UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) ∧
          (∀ s ∈ L.faces, ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
            ∀ y ∈ convexHull ℝ (s : Set (Ambient p)), dist x y < ε) := by
  let Q := innerCollarOuter p M
  obtain ⟨W,hW⟩ := innerCollarOuter_finite_vertex_hull hp hlarge
  have h0W : (0 : Ambient p) ∈ interior (convexHull ℝ (W : Set (Ambient p))) := by
    rw [hW]
    exact innerCollarOuter_zero_mem_interior hp hlarge
  obtain ⟨support,hclosed,hopen⟩ := finite_vertex_hull_strict_halfspaces W ⟨0,h0W⟩
  have hQopen : interior Q={x | ∀ q ∈ support, q.eval x < 0} := by
    rw [hW] at hopen
    exact hopen
  obtain ⟨small,hsmall⟩ := exists_small_cell_comparisons Q (innerCollarOuter_isCompact hp hlarge) hε
  let supportTests := support.image (fun q => (q,(zeroForm : Form (Ambient p))))
  let tests := packetRootBoundaryTests p M ∪
    (supportTests ∪ (((compressionTentExpression p M A a₀ r₀).tests ∪ extra) ∪ small))
  have hrootTests : packetRootBoundaryTests p M ⊆ tests := fun _ hq => Finset.mem_union_left _ hq
  have hsupportTests : supportTests ⊆ tests :=
    fun _ hq => Finset.mem_union_right _ (Finset.mem_union_left _ hq)
  have hcompression : (compressionTentExpression p M A a₀ r₀).tests ⊆ tests :=
    fun _ hq => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hq)))
  have hextra : extra ⊆ tests :=
    fun _ hq => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
  have hsmallTests : small ⊆ tests :=
    fun _ hq => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hq))
  obtain ⟨O,hOspace,hOfinite,hOsub,hOsign⟩ :=
    convex_hull_boundary_comparison_triangulation W h0W tests
  rw [hW] at hOspace hOsub
  have hrootSigns {x y : Ambient p} (hxy : PreservesComparisons tests x y) :
      boundarySignsPreserved p M x y := by
    intro i
    have hi := hrootTests (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simpa only [zeroForm_eval] using hxy (packetBoundaryForm p M i,zeroForm) hi
  have houterSigns {x y : Ambient p} (hx : x ∈ frontier Q) (hy : y ∈ Q)
      (hxy : PreservesComparisons tests x y) : y ∈ frontier Q := by
    have hnot : ¬ ∀ q ∈ support, q.eval x < 0 := by
      intro h
      exact hx.2 (hQopen.symm ▸ h)
    push Not at hnot
    obtain ⟨q,hq,hqx⟩ := hnot
    have hqtest : (q,zeroForm) ∈ tests :=
      hsupportTests (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
    have hqy : 0 ≤ q.eval y := by
      have h := (hxy (q,zeroForm) hqtest).2
      simpa only [zeroForm_eval] using h (by simpa only [zeroForm_eval] using hqx)
    refine ⟨subset_closure hy,?_⟩
    intro hyint
    rw [hQopen] at hyint
    exact not_lt_of_ge hqy (hyint q hq)
  refine ⟨tests,O,hOspace,hOfinite,hOsub,hextra,?_⟩
  intro B hBspace hBfinite hBsign
  have hdis : Disjoint B.space O.space := by
    rw [hBspace,hOspace]
    apply Set.disjoint_left.mpr
    intro x hxB hxO
    exact hxO.2 (root_closure_inside_innerCollarOuter hp hlarge (frontier_subset_closure hxB))
  let T := disjointUnionComplex B O hdis
  let D := frontier (rootOpen p M) ∪ frontier Q
  let C := Q \ rootOpen p M
  have hTspace : T.space=D := by
    rw [disjointUnionComplex_space,hBspace,hOspace]
  have hTsign : ∀ s ∈ T.faces, ∀ q ∈ tests,
      UniformComparison (convexHull ℝ (s : Set (Ambient p))) q := by
    intro s hs q hq
    rcases hs with hs|hs
    · exact hBsign s hs q hq
    · exact hOsign s hs q hq
  have hCQ : C ⊆ convexHull ℝ (W : Set (Ambient p)) := by
    rw [hW]
    exact fun _ hx => hx.1
  have hDC : D ⊆ C := by
    intro x hx
    have hxf : x ∈ frontier (packetInnerCollar p M) := by
      rwa [frontier_packetInnerCollar hp hlarge]
    have hxc := frontier_subset_closure hxf
    rwa [closure_packetInnerCollar hp hlarge] at hxc
  have hCweak : ∀ x ∈ C, ∀ y ∈ convexHull ℝ (W : Set (Ambient p)),
      PreservesComparisons tests x y → y ∈ C := by
    intro x hx y hy hxy
    rw [hW] at hy
    exact ⟨hy,not_rootOpen_of_boundarySigns hx.2 (hrootSigns hxy)⟩
  have hDweak : ∀ x ∈ D, ∀ y ∈ convexHull ℝ (W : Set (Ambient p)),
      PreservesComparisons tests x y → y ∈ D := by
    intro x hx y hy hxy
    rw [hW] at hy
    rcases hx with hx|hx
    · exact Or.inl (frontier_rootOpen_of_boundarySigns hp hlarge hx (hrootSigns hxy))
    · exact Or.inr (houterSigns hx hy hxy)
  obtain ⟨L,hLspace,hLfinite,hLpres,_hLcell,_hLsub,hLsign⟩ :=
    extend_resolved_carrier W tests C D hCQ hDC hCweak hDweak T hTspace
      (disjointUnionComplex_finite_faces B O hdis hBfinite hOfinite) hTsign
  have hTroot : restrictComplex T (frontier (rootOpen p M))=B := by
    simpa only [hBspace] using disjointUnionComplex_restrict_left B O hdis
  have hTouter : restrictComplex T (frontier Q)=O := by
    simpa only [hOspace] using disjointUnionComplex_restrict_right B O hdis
  refine ⟨L,hLspace.trans (closure_packetInnerCollar hp hlarge).symm,hLfinite,?_,?_,?_,?_,?_⟩
  · rw [← restrictComplex_nested_of_subset L (show frontier (rootOpen p M) ⊆ D from
      subset_union_left),hLpres,hTroot]
  · rw [← restrictComplex_nested_of_subset L (show frontier Q ⊆ D from
      subset_union_right),hLpres,hTouter]
  · intro s hs h
    exact compression_affine_of_uniform_comparisons p M A a₀ r₀ _
      (fun q hq => hLsign s hs q (hcompression hq)) h
  · exact fun s hs q hq => hLsign s hs q (hextra hq)
  · intro s hs
    apply hsmall _ (convexHull_nonempty_iff.mpr (L.nonempty_of_mem_faces hs)) ?_
      (fun q hq => hLsign s hs q (hsmallTests hq))
    intro x hx
    have hxL := L.convexHull_subset_space hs hx
    rw [hLspace] at hxL
    exact hxL.1

end RitzPk.PacketPacking
