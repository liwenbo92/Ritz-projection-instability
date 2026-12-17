import RitzPk.Completion.HighDim.PacketBoundaryCopies
import RitzPk.Completion.HighDim.PacketRelativeCap

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

theorem packet_common_cap_frame {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (A : Z p) (a₀ r₀ : ℝ)
    (extra : Finset (Form (Ambient p) × Form (Ambient p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B C F : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      B.space=frontier (rootOpen p M) ∧ B.faces.Finite ∧
      C.space=closure (rootOpen p M) ∧ C.faces.Finite ∧
      F.space=closure (packetFrameProduct hp hlarge) ∧ F.faces.Finite ∧
      restrictComplex C (frontier (rootOpen p M))=B ∧
      restrictComplex F (frontier (rootOpen p M))=B ∧
      (∀ i, let Ci := RitzMain.Geometry.simplicialComplexAffineImage C (childProductAffine hp hlarge i) (childProductAffine_injective hp hlarge i)
        Ci.space=closedChildProduct hp hlarge i ∧ Ci.faces.Finite ∧
        restrictComplex Ci (childProduct hp hlarge i '' frontier (rootOpen p M))=
          childBoundaryCopy hp hlarge B i ∧
        restrictComplex F (childProduct hp hlarge i '' frontier (rootOpen p M))=
          childBoundaryCopy hp hlarge B i) ∧
      (∀ s ∈ C.faces, ∀ h : ℝ, ∃ g : Ambient p →ᵃ[ℝ] Ambient p,
        ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
          (x.1,ScaleCompression.phi (ambientRadius p M A a₀ r₀ x.1) h x.2)=g x) ∧
      (∀ s ∈ F.faces, ∀ h : ℝ, ∃ g : Ambient p →ᵃ[ℝ] Ambient p,
        ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
          (x.1,ScaleCompression.phi (ambientRadius p M A a₀ r₀ x.1) h x.2)=g x) ∧
      (∀ s ∈ C.faces, ∀ q ∈ extra,
        UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) ∧
      (∀ s ∈ F.faces, ∀ q ∈ extra,
        UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) ∧
      (∀ s ∈ C.faces, ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
        ∀ y ∈ convexHull ℝ (s : Set (Ambient p)), dist x y < ε) ∧
      (∀ s ∈ F.faces, ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
        ∀ y ∈ convexHull ℝ (s : Set (Ambient p)), dist x y < ε) := by
  obtain ⟨V,hV⟩ := outerClosedBox_finite_vertex_hull hp hlarge
  have hcompact : IsCompact (outerClosedBox p M) := by
    rw [← hV]
    exact V.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨small,hsmall⟩ := exists_small_cell_comparisons (outerClosedBox p M) hcompact hε
  let tests := packetCompleteBoundaryTests hp hlarge ∪
    (((compressionTentExpression p M A a₀ r₀).tests ∪ extra) ∪ small)
  let copies := pulledBackComparisons (childProductAffine hp hlarge) (fun _ => tests)
  let total := tests ∪ copies
  have hboundary : packetCompleteBoundaryTests hp hlarge ⊆ tests :=
    fun _ hq => Finset.mem_union_left _ hq
  have hcompression : (compressionTentExpression p M A a₀ r₀).tests ⊆ tests :=
    fun _ hq => Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
  have hextra : extra ⊆ tests :=
    fun _ hq => Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
  have hsmalltests : small ⊆ tests :=
    fun _ hq => Finset.mem_union_right _ (Finset.mem_union_right _ hq)
  have htotal : tests ⊆ total := fun _ hq => Finset.mem_union_left _ hq
  obtain ⟨B,hBspace,hBfinite,hBsub,hBsign⟩ :=
    notched_boundary_comparison_triangulation hp hlarge total
  obtain ⟨C,hCspace,hCfinite,hCpres,_hCcell,_hCsub,hCsign⟩ :=
    extend_notched_cap_source hp hlarge total B hBspace hBfinite hBsub hBsign
  obtain ⟨T,hTspace,hTfinite,hTroot,hTchild,hTfaces⟩ :=
    packet_boundary_copies hp hlarge B hBspace hBfinite
  have hTsign : ∀ s ∈ T.faces, ∀ q ∈ tests,
      UniformComparison (convexHull ℝ (s : Set (Ambient p))) q := by
    intro s hs q hq
    rcases hTfaces s hs with hsB|⟨i,hsi⟩
    · exact hBsign s hsB q (htotal hq)
    · obtain ⟨t,ht,rfl⟩ :=
        (RitzMain.Geometry.simplicialComplexAffineImage_mem_faces B
          (childProductAffine hp hlarge i) (childProductAffine_injective hp hlarge i) s).mp hsi
      exact source_comparisons_pushforward (childProductAffine hp hlarge) (fun _ => tests) B
        (fun t ht q hq => hBsign t ht q (Finset.mem_union_right _ hq)) i ht hq
  obtain ⟨F,hFspace,hFfinite,hFpres,_hFcell,_hFsub,hFsign⟩ :=
    extend_packet_frame_source hp hlarge tests hboundary T hTspace hTfinite hTsign
  have hroot_sub : frontier (rootOpen p M) ⊆ frontier (packetFrameProduct hp hlarge) := by
    rw [frontier_packetFrameProduct]
    exact subset_union_left
  have hchild_sub (i : Fin (childCount p M)) :
      childProduct hp hlarge i '' frontier (rootOpen p M) ⊆
        frontier (packetFrameProduct hp hlarge) := by
    rw [frontier_packetFrameProduct]
    exact (subset_iUnion (fun j => childProduct hp hlarge j '' frontier (rootOpen p M)) i).trans
      subset_union_right
  have hFroot : restrictComplex F (frontier (rootOpen p M))=B := by
    rw [← restrictComplex_nested_of_subset F hroot_sub,hFpres,hTroot]
  have hFchild (i : Fin (childCount p M)) :
      restrictComplex F (childProduct hp hlarge i '' frontier (rootOpen p M))=
        childBoundaryCopy hp hlarge B i := by
    rw [← restrictComplex_nested_of_subset F (hchild_sub i),hFpres,hTchild i]
  have hCouter : C.space ⊆ outerClosedBox p M := by
    rw [hCspace]
    exact closure_rootOpen_subset_outerClosedBox p M
  have hFouter : F.space ⊆ outerClosedBox p M := by
    rw [hFspace,closure_packetFrameProduct]
    exact fun _ hx => closure_rootOpen_subset_outerClosedBox p M hx.1
  refine ⟨B,C,F,hBspace,hBfinite,hCspace,hCfinite,hFspace,hFfinite,hCpres,hFroot,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨?_,RitzMain.Geometry.simplicialComplexAffineImage_finite_faces
      C (childProductAffine hp hlarge i) (childProductAffine_injective hp hlarge i) hCfinite,
      ?_,hFchild i⟩
    · rw [RitzMain.Geometry.simplicialComplexAffineImage_space,hCspace] <;> rfl
    · change restrictComplex
        (RitzMain.Geometry.simplicialComplexAffineImage C (childProductAffine hp hlarge i)
          (childProductAffine_injective hp hlarge i))
        (childProductAffine hp hlarge i '' frontier (rootOpen p M))=_
      rw [affineImage_restrict,hCpres] <;> rfl
  · intro s hs h
    exact compression_affine_of_uniform_comparisons p M A a₀ r₀ _
      (fun q hq => hCsign s hs q (htotal (hcompression hq))) h
  · intro s hs h
    exact compression_affine_of_uniform_comparisons p M A a₀ r₀ _
      (fun q hq => hFsign s hs q (hcompression hq)) h
  · exact fun s hs q hq => hCsign s hs q (htotal (hextra hq))
  · exact fun s hs q hq => hFsign s hs q (hextra hq)
  · intro s hs
    exact hsmall _ (convexHull_nonempty_iff.mpr (C.nonempty_of_mem_faces hs))
      ((C.convexHull_subset_space hs).trans hCouter)
      (fun q hq => hCsign s hs q (htotal (hsmalltests hq)))
  · intro s hs
    exact hsmall _ (convexHull_nonempty_iff.mpr (F.nonempty_of_mem_faces hs))
      ((F.convexHull_subset_space hs).trans hFouter)
      (fun q hq => hFsign s hs q (hsmalltests hq))

end RitzPk.PacketPacking
