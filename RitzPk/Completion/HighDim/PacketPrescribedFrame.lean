import RitzPk.Completion.HighDim.PacketBoundaryComparisons

/-!
# Extend a prescribed complete packet frontier through the actual frame

One arrangement of the actual outer envelope is selected by membership in
the actual closed frame. The complete parent/child weak comparisons prove
coverage of this selection and of its frontier faces. A uniformly signed
prescribed boundary simplex has a sign representative and therefore lies
wholly in one selected frontier face, including equality strata.

Protected relative coning consequently preserves the given complete
frontier complex literally. Its input is a genuine prescribed boundary,
not a supplied frame triangulation or a material realization. The next
consumer selects that boundary once and takes the actual child images.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

variable {p M : ℕ} (hp : 0 < p) (hlarge : 100*100^p < M)

def packetEnvelopeResolvedFaces (p M : ℕ)
    (tests : Finset (Form (Ambient p) × Form (Ambient p))) : Set (Set (Ambient p)) :=
  resolvedFaces {outerClosedBox p M} tests

def packetFrameResolvedCells (tests : Finset (Form (Ambient p) × Form (Ambient p))) :
    Set (Set (Ambient p)) :=
  {P | P ∈ packetEnvelopeResolvedFaces p M tests ∧ P ⊆ closure (packetFrameProduct hp hlarge)}

def packetFrontierResolvedCells (tests : Finset (Form (Ambient p) × Form (Ambient p))) :
    Set (Set (Ambient p)) :=
  {P | P ∈ packetEnvelopeResolvedFaces p M tests ∧ P ⊆ frontier (packetFrameProduct hp hlarge)}

private theorem envelopeCutCells_poly
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (tests : Finset (Form (Ambient p) × Form (Ambient p))) :
    ∀ P ∈ cutFamily {outerClosedBox p M}
      (fun q : tests => comparisonLin q.val) (fun q : tests => comparisonLevel q.val),
      ∃ W : Finset (Ambient p), convexHull ℝ (W : Set (Ambient p))=P := by
  intro P hP
  apply cutFamily_finite_vertex_hull (C := {outerClosedBox p M}) ?_ hP
  intro Q hQ
  have hQ' : Q=outerClosedBox p M := hQ
  subst Q
  exact outerClosedBox_finite_vertex_hull hp hlarge

private theorem envelopeCutCells_inter
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (tests : Finset (Form (Ambient p) × Form (Ambient p))) :
    ∀ P ∈ cutFamily {outerClosedBox p M}
      (fun q : tests => comparisonLin q.val) (fun q : tests => comparisonLevel q.val),
    ∀ Q ∈ cutFamily {outerClosedBox p M}
      (fun q : tests => comparisonLin q.val) (fun q : tests => comparisonLevel q.val),
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) := by
  intro P hP Q hQ
  apply cutFamily_inter_isExposed (C := {outerClosedBox p M}) ?_ hP hQ
  intro A hA B hB
  have hA' : A=outerClosedBox p M := hA
  have hB' : B=outerClosedBox p M := hB
  subst A
  subst B
  simpa only [inter_self] using
    And.intro (IsExposed.refl (𝕜 := ℝ) (outerClosedBox p M))
      (IsExposed.refl (𝕜 := ℝ) (outerClosedBox p M))

theorem packetEnvelopeResolvedFaces_finite
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (tests : Finset (Form (Ambient p) × Form (Ambient p))) :
    (packetEnvelopeResolvedFaces p M tests).Finite :=
  finite_polytopalFaceClosure (cutFamily_finite _ (finite_singleton _) _ _)
    (envelopeCutCells_poly hp hlarge tests)

theorem packetEnvelopeResolvedFaces_poly
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (tests : Finset (Form (Ambient p) × Form (Ambient p)))
    {P : Set (Ambient p)} (hP : P ∈ packetEnvelopeResolvedFaces p M tests) :
    ∃ W : Finset (Ambient p), convexHull ℝ (W : Set (Ambient p))=P :=
  polytopalFaceClosure_finite_vertex_hull (envelopeCutCells_poly hp hlarge tests) hP

theorem packetEnvelopeResolvedFaces_inter
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (tests : Finset (Form (Ambient p) × Form (Ambient p)))
    {P Q : Set (Ambient p)} (hP : P ∈ packetEnvelopeResolvedFaces p M tests)
    (hQ : Q ∈ packetEnvelopeResolvedFaces p M tests) :
    IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) :=
  polytopalFaceClosure_inter_isExposed (envelopeCutCells_poly hp hlarge tests)
    (envelopeCutCells_inter hp hlarge tests) hP hQ

theorem packetEnvelopeResolvedFaces_closed
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (tests : Finset (Form (Ambient p) × Form (Ambient p)))
    {P Q : Set (Ambient p)} (hP : P ∈ packetEnvelopeResolvedFaces p M tests)
    (hPQ : IsExposed ℝ P Q) (hQne : Q.Nonempty) :
    Q ∈ packetEnvelopeResolvedFaces p M tests :=
  polytopalFaceClosure_closed_under_subfaces (envelopeCutCells_poly hp hlarge tests) hP hPQ hQne

theorem sUnion_packetFrameResolvedCells
    (tests : Finset (Form (Ambient p) × Form (Ambient p)))
    (htests : packetCompleteBoundaryTests hp hlarge ⊆ tests) :
    ⋃₀ packetFrameResolvedCells hp hlarge tests=closure (packetFrameProduct hp hlarge) := by
  apply Subset.antisymm
  · rintro x ⟨P,hP,hx⟩
    exact hP.2 hx
  · intro x hx
    have hxroot : x ∈ closure (rootOpen p M) := by
      rw [closure_packetFrameProduct] at hx
      exact hx.1
    obtain ⟨G,hG,hxG,_hGouter,hweak⟩ := resolved_face_preserving_weak_comparisons
      {outerClosedBox p M} tests (by simp)
      (closure_rootOpen_subset_outerClosedBox p M hxroot)
    refine ⟨G,⟨hG,?_⟩,hxG⟩
    intro y hy
    apply closure_frame_of_complete_comparisons hp hlarge hx
    intro q hq
    exact ⟨fun h => (hweak q (htests hq)).1 h y hy,
      fun h => (hweak q (htests hq)).2 h y hy⟩

theorem sUnion_packetFrontierResolvedCells
    (tests : Finset (Form (Ambient p) × Form (Ambient p)))
    (htests : packetCompleteBoundaryTests hp hlarge ⊆ tests) :
    ⋃₀ packetFrontierResolvedCells hp hlarge tests=frontier (packetFrameProduct hp hlarge) := by
  apply Subset.antisymm
  · rintro x ⟨P,hP,hx⟩
    exact hP.2 hx
  · intro x hx
    have hxroot : x ∈ closure (rootOpen p M) := by
      have hxc := frontier_subset_closure hx
      rw [closure_packetFrameProduct] at hxc
      exact hxc.1
    obtain ⟨G,hG,hxG,_hGouter,hweak⟩ := resolved_face_preserving_weak_comparisons
      {outerClosedBox p M} tests (by simp)
      (closure_rootOpen_subset_outerClosedBox p M hxroot)
    refine ⟨G,⟨hG,?_⟩,hxG⟩
    intro y hy
    apply frontier_frame_of_complete_comparisons hp hlarge hx
    intro q hq
    exact ⟨fun h => (hweak q (htests hq)).1 h y hy,
      fun h => (hweak q (htests hq)).2 h y hy⟩

/-- This discharges whole-hull subordination from the real carrier and
uniform signs; it does not require an input saying a fitted cell exists. -/
theorem boundary_convex_set_subordinate
    (tests : Finset (Form (Ambient p) × Form (Ambient p)))
    (htests : packetCompleteBoundaryTests hp hlarge ⊆ tests)
    {S : Set (Ambient p)} (hSne : S.Nonempty) (hconv : Convex ℝ S)
    (hS : S ⊆ frontier (packetFrameProduct hp hlarge))
    (hsign : ∀ q ∈ tests, UniformComparison S q) :
    ∃ P ∈ packetFrontierResolvedCells hp hlarge tests, S ⊆ P := by
  have hSouter : S ⊆ outerClosedBox p M := by
    intro x hx
    have hxc := frontier_subset_closure (hS hx)
    rw [closure_packetFrameProduct] at hxc
    exact closure_rootOpen_subset_outerClosedBox p M hxc.1
  obtain ⟨x,hx,G,hG,hSG,_hGouter,hweak⟩ := resolved_face_containing_uniform_convex
    {outerClosedBox p M} tests (by simp) hSouter hSne hconv hsign
  refine ⟨G,⟨hG,?_⟩,hSG⟩
  intro y hy
  apply frontier_frame_of_complete_comparisons hp hlarge (hS hx)
  intro q hq
  exact ⟨fun h => (hweak q (htests hq)).1 h y hy,
    fun h => (hweak q (htests hq)).2 h y hy⟩

/-- The actual frame is filled while preserving every face of the one
given complete frontier mesh. All additional comparisons are resolved on
whole resulting simplices. No independent boundary mesh is chosen. -/
theorem extend_packet_frame_source
    (tests : Finset (Form (Ambient p) × Form (Ambient p)))
    (htests : packetCompleteBoundaryTests hp hlarge ⊆ tests)
    (B : _root_.Geometry.SimplicialComplex ℝ (Ambient p))
    (hBspace : B.space=frontier (packetFrameProduct hp hlarge)) (hBfinite : B.faces.Finite)
    (hBsign : ∀ s ∈ B.faces, ∀ q ∈ tests,
      UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      L.space=closure (packetFrameProduct hp hlarge) ∧ L.faces.Finite ∧
      restrictComplex L (frontier (packetFrameProduct hp hlarge))=B ∧
      (∀ P ∈ packetFrameResolvedCells hp hlarge tests, (restrictComplex L P).space=P) ∧
      (∀ s ∈ L.faces, ∃ P ∈ packetFrameResolvedCells hp hlarge tests,
        convexHull ℝ (s : Set (Ambient p)) ⊆ P) ∧
      (∀ s ∈ L.faces, ∀ q ∈ tests,
        UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) := by
  let C := packetFrameResolvedCells hp hlarge tests
  let D := packetFrontierResolvedCells hp hlarge tests
  obtain ⟨L,hspace,hfinite,hpres,hcell,hsub⟩ := extend_prescribed_source C D
    (fun _ hP => ⟨hP.1,hP.2.trans frontier_subset_closure⟩)
    ((packetEnvelopeResolvedFaces_finite hp hlarge tests).subset (fun _ hP => hP.1))
    (fun _ hP => hP.1.1)
    (fun _ hP => packetEnvelopeResolvedFaces_poly hp hlarge tests hP.1)
    (fun _ hP _ hQ => packetEnvelopeResolvedFaces_inter hp hlarge tests hP.1 hQ.1)
    (fun _ hP _ hPQ hne =>
      ⟨packetEnvelopeResolvedFaces_closed hp hlarge tests hP.1 hPQ hne,hPQ.subset.trans hP.2⟩)
    (fun _ hP _ hPQ hne =>
      ⟨packetEnvelopeResolvedFaces_closed hp hlarge tests hP.1 hPQ hne,hPQ.subset.trans hP.2⟩)
    B (hBspace.trans (sUnion_packetFrontierResolvedCells hp hlarge tests htests).symm) hBfinite
    (fun s hs => boundary_convex_set_subordinate hp hlarge tests htests
      (convexHull_nonempty_iff.mpr (B.nonempty_of_mem_faces hs)) (convex_convexHull ℝ _)
      (by intro x hx; rw [← hBspace]; exact B.convexHull_subset_space hs hx)
      (hBsign s hs))
  refine ⟨L,hspace.trans (sUnion_packetFrameResolvedCells hp hlarge tests htests),hfinite,
    ?_,hcell,hsub,?_⟩
  · simpa only [D,sUnion_packetFrontierResolvedCells hp hlarge tests htests] using hpres
  · intro s hs q hq
    obtain ⟨P,hP,hsP⟩ := hsub s hs
    exact comparison_mono hsP (resolvedFaces_comparison {outerClosedBox p M} tests hP.1 hq)

end RitzPk.PacketPacking
