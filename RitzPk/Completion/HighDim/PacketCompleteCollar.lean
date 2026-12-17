import RitzPk.Completion.HighDim.PacketEnclosingShell

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

variable {n M : ℕ} {hp : 0 < n} {hlarge : 100*100^n < M}
  {σ : Fin (childCount n M) → Bool}
  {P : NetworkTrialPatches hp hlarge σ} {Q : CubicalRoutingSeed hp hlarge σ}
  {ε : ℝ}
  {extra : Finset (AffineExpressions.Form (Ambient n) × AffineExpressions.Form (Ambient n))}

/-- The actual open full collar uses the simplex only as its outer body.
Its inner hole is the original complete closed notched parent. -/
def packetCompleteCollar (b : AffineBasis (Fin (n+3)) ℝ (Ambient n)) (M : ℕ) : Set (Ambient n) :=
  interior (convexHull ℝ (range b)) \ closure (rootOpen n M)

theorem packetCompleteCollar_open (b : AffineBasis (Fin (n+3)) ℝ (Ambient n)) (M : ℕ) :
    IsOpen (packetCompleteCollar b M) := isOpen_interior.sdiff isClosed_closure

namespace PacketEnclosingShell
variable {O : _root_.Geometry.SimplicialComplex ℝ (Ambient n)}
  (S : PacketEnclosingShell hp hlarge O)

theorem outer_compact : IsCompact (convexHull ℝ (range S.basis)) :=
  (finite_range S.basis).isCompact_convexHull ℝ

theorem outer_closure_interior : closure (interior (convexHull ℝ (range S.basis)))=
    convexHull ℝ (range S.basis) := by
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    ⟨0,S.originInterior⟩,S.outer_compact.isClosed.closure_eq]

theorem parent_inside_outer : closure (rootOpen n M) ⊆
    interior (convexHull ℝ (range S.basis)) :=
  (root_closure_inside_innerCollarOuter hp hlarge).trans (interior_subset.trans S.innerInside)

theorem completeCollar_closure : closure (packetCompleteCollar S.basis M)=
    convexHull ℝ (range S.basis) \ rootOpen n M := by
  rw [packetCompleteCollar,closure_sdiff_closed_inside isOpen_interior isClosed_closure
    S.parent_inside_outer,S.outer_closure_interior,rootOpen_regularOpen]

theorem completeCollar_regularOpen : interior (closure (packetCompleteCollar S.basis M))=
    packetCompleteCollar S.basis M := by
  rw [S.completeCollar_closure]
  change interior (convexHull ℝ (range S.basis) ∩ (rootOpen n M)ᶜ)=_
  rw [interior_inter,interior_compl] <;> rfl

theorem completeCollar_frontier : frontier (packetCompleteCollar S.basis M)=
    frontier (rootOpen n M) ∪ frontier (convexHull ℝ (range S.basis)) := by
  rw [(packetCompleteCollar_open S.basis M).frontier_eq,S.completeCollar_closure]
  ext x
  constructor
  · rintro ⟨⟨hxB,hxroot⟩,hxout⟩
    by_cases hxint : x ∈ interior (convexHull ℝ (range S.basis))
    · left
      rw [(rootOpen_isOpen n M).frontier_eq]
      refine ⟨?_,hxroot⟩
      by_contra hxcl
      exact hxout ⟨hxint,hxcl⟩
    · exact Or.inr ⟨subset_closure hxB,hxint⟩
  · rintro (hx|hx)
    · rw [(rootOpen_isOpen n M).frontier_eq] at hx
      exact ⟨⟨interior_subset (S.parent_inside_outer hx.1),hx.2⟩,fun h => h.2 hx.1⟩
    · have hxB : x ∈ convexHull ℝ (range S.basis) := by
        simpa only [S.outer_compact.isClosed.closure_eq] using hx.1
      refine ⟨⟨hxB,?_⟩,fun h => hx.2 h.1⟩
      intro hxroot
      exact hx.2 (S.parent_inside_outer (subset_closure hxroot))

end PacketEnclosingShell

/-- Complete collar output whose outer simplex, shell and matching were
all produced from the same already fixed common source. -/
structure CompletedPacketCollar
    (T : ConstantNetworkMesh P Q (parentWidth n M) (routingSlabWidth M) 1 extra ε) where
  enclosure : PacketEnclosingShell hp hlarge T.outer
  complex : _root_.Geometry.SimplicialComplex ℝ (Ambient n)
  finite : complex.faces.Finite
  space : complex.space=closure (packetCompleteCollar enclosure.basis M)
  faces : ∀ s, s ∈ complex.faces ↔ s ∈ T.collar.faces ∨ s ∈ enclosure.shell.faces
  rootRestriction : restrictComplex complex (frontier (rootOpen n M))=T.root
  outerRestriction : restrictComplex complex (frontier (convexHull ℝ (range enclosure.basis)))=
    simplexBoundaryComplex enclosure.basis

namespace ConstantNetworkMesh
variable (T : ConstantNetworkMesh P Q (parentWidth n M) (routingSlabWidth M) 1 extra ε)

theorem completedPacketCollar_exists : Nonempty (CompletedPacketCollar T) := by
  obtain ⟨S⟩ := packetEnclosingShell_exists hp hlarge T.outer T.outer_space
    T.outer_finite T.outer_supporting
  have hOi : T.outer ≤ T.collar :=
    le_of_restrictComplex_eq T.collar T.outer _ T.collar_outer
  have hmeet : T.collar.space ∩ S.shell.space ⊆ T.outer.space := by
    intro x hx
    rw [T.collar_space,closure_packetInnerCollar hp hlarge] at hx
    rw [S.space] at hx
    rw [T.outer_space]
    exact ⟨subset_closure hx.1.1,hx.2.2⟩
  let K := commonSubcomplexJoin T.collar S.shell T.outer hOi S.inner_le hmeet
  have hspace : K.space=convexHull ℝ (range S.basis) \ rootOpen n M := by
    dsimp only [K]
    rw [commonSubcomplexJoin_space,T.collar_space,closure_packetInnerCollar hp hlarge,S.space]
    ext x
    constructor
    · rintro (hx|hx)
      · exact ⟨interior_subset (S.innerInside hx.1),hx.2⟩
      · exact ⟨hx.1,fun hr => hx.2
          (root_closure_inside_innerCollarOuter hp hlarge (subset_closure hr))⟩
    · intro hx
      by_cases hxP : x ∈ innerCollarOuter n M
      · exact Or.inl ⟨hxP,hx.2⟩
      · exact Or.inr ⟨hx.1,fun hxi => hxP (interior_subset hxi)⟩
  have hSroot : Disjoint S.shell.space (frontier (rootOpen n M)) := by
    apply Set.disjoint_left.mpr
    intro x hx hxroot
    rw [S.space] at hx
    exact hx.2 (root_closure_inside_innerCollarOuter hp hlarge (frontier_subset_closure hxroot))
  have hLouter : Disjoint T.collar.space (frontier (convexHull ℝ (range S.basis))) := by
    apply Set.disjoint_left.mpr
    intro x hx hxouter
    rw [T.collar_space,closure_packetInnerCollar hp hlarge] at hx
    exact hxouter.2 (S.innerInside hx.1)
  refine ⟨{
    enclosure := S, complex := K
    finite := commonSubcomplexJoin_finite_faces T.collar S.shell T.outer hOi S.inner_le hmeet
      T.collar_finite S.finite
    space := hspace.trans S.completeCollar_closure.symm
    faces := fun s => commonSubcomplexJoin_mem_faces T.collar S.shell T.outer hOi S.inner_le hmeet s
    rootRestriction := ?_, outerRestriction := ?_ }⟩
  · change restrictComplex (compatibleUnionComplex T.collar S.shell _) (frontier (rootOpen n M))=_
    rw [compatibleUnionComplex_restrict_left_of_disjoint T.collar S.shell _ hSroot,T.collar_root]
  · change restrictComplex (compatibleUnionComplex T.collar S.shell _)
      (frontier (convexHull ℝ (range S.basis)))=_
    rw [compatibleUnionComplex_restrict_right_of_disjoint T.collar S.shell _ hLouter,S.outerRestriction]

end ConstantNetworkMesh

namespace CompletedPacketCollar
variable {T : ConstantNetworkMesh P Q (parentWidth n M) (routingSlabWidth M) 1 extra ε}
  (C : CompletedPacketCollar T)

/-- Literal union of the unchanged inner layer and the new fixed shell
is already sufficient; no compression-driven refinement is performed. -/
theorem compression_faceAffine (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1) :
    IsFaceAffine (sourcePhysicalComplex C.complex)
      (packetPhysicalCompression hp hlarge (routingSlabWidth M) 1 h
        (routingSlabWidth_bounds hp hlarge).1 (by norm_num) hh hh') := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := (simplicialComplexAffineImage_mem_faces C.complex
    (joinCoordinateAffine n) (joinCoordinateAffine_injective n) s).mp hs
  rcases (C.faces t).mp ht with ht|ht
  · exact T.physicalCompression_collar_faceAffine h
      (routingSlabWidth_bounds hp hlarge).1 (by norm_num) hh hh'
      _ ⟨t,ht,rfl⟩
  · exact C.enclosure.compression_faceAffine h hh hh' _ ⟨t,ht,rfl⟩

end CompletedPacketCollar
end RitzPk.PacketPacking
