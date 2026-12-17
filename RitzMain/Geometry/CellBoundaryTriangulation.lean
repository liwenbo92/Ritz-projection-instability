import RitzMain.Geometry.CoherentPolytopalTriangulations
import RitzMain.Geometry.PrescribedSubcomplex

/-!
Actual boundary complexes assembled from already constructed lower-rank cells.

All generators are the actual nonempty proper exposed faces of the cell. Their
smaller affine ranks put them in the existing coherent family. The resulting
complex covers the intrinsic frontier, keeps every local face triangulation,
and keeps precisely the given prescribed simplices on the selected region.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rankTruncatedCells (C : Set (Set E)) (n : ℕ) : Set (Set E) :=
  {P | P ∈ C ∧ polytopalFaceRank P < n}

theorem mem_rankTruncatedCells {C : Set (Set E)} {n : ℕ} {P : Set E} :
    P ∈ rankTruncatedCells C n ↔ P ∈ C ∧ polytopalFaceRank P < n := Iff.rfl

theorem rankTruncatedCells_subset (C : Set (Set E)) (n : ℕ) :
    rankTruncatedCells C n ⊆ C := fun _ hP => hP.1

theorem rankTruncatedCells_mono {C : Set (Set E)} {n m : ℕ} (hnm : n ≤ m) :
    rankTruncatedCells C n ⊆ rankTruncatedCells C m :=
  fun _ hP => ⟨hP.1, hP.2.trans_le hnm⟩

theorem rankTruncatedCells_inter_isExposed {C : Set (Set E)} (n : ℕ)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q)) :
    ∀ P ∈ rankTruncatedCells C n, ∀ Q ∈ rankTruncatedCells C n,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) :=
  fun P hP Q hQ => hinter P hP.1 Q hQ.1

variable [FiniteDimensional ℝ E]

theorem rankTruncatedCells_closed_under_subfaces {C : Set (Set E)} (n : ℕ)
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C) :
    ∀ P ∈ rankTruncatedCells C n, ∀ F,
      IsExposed ℝ P F → F.Nonempty → F ∈ rankTruncatedCells C n := by
  intro P hP F hPF hne
  exact ⟨hclosed P hP.1 F hPF hne,
    (polytopalFaceRank_le_of_exposed hPF hne).trans_lt hP.2⟩

theorem properSupportingFaces_subset_rankTruncatedCells {C : Set (Set E)} {n : ℕ}
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    {P : Set E} (hPC : P ∈ C) (hrank : polytopalFaceRank P ≤ n) :
    properSupportingFaces P ⊆ rankTruncatedCells C n := by
  intro F hF
  exact ⟨hclosed P hPC F hF.2.2 hF.1,
    (polytopalFaceRank_lt_of_proper_exposed hF.2.2 hF.1 hF.2.1).trans_le hrank⟩

section Boundary

variable (C : Set (Set E)) (n : ℕ)
    (K : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    (hspace : ∀ F ∈ rankTruncatedCells C n, (K F).space = F)
    (hcoh : cellTriangulationsCoherent (rankTruncatedCells C n) K)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    (P : Set E) (hPC : P ∈ C) (hrank : polytopalFaceRank P ≤ n)

/-- The boundary is glued from the actual proper face family, whose members
already lie in the constructed lower-rank family. -/
def cellBoundaryComplex : _root_.Geometry.SimplicialComplex ℝ E :=
  coherentUnionComplex (rankTruncatedCells C n) (properSupportingFaces P)
    (properSupportingFaces_subset_rankTruncatedCells hclosed hPC hrank) K hspace hcoh
    (rankTruncatedCells_inter_isExposed n hinter)
    (rankTruncatedCells_closed_under_subfaces n hclosed)

theorem cellBoundaryComplex_mem_faces (s : Finset E) :
    s ∈ (cellBoundaryComplex C n K hspace hcoh hinter hclosed P hPC hrank).faces ↔
      ∃ F ∈ properSupportingFaces P, s ∈ (K F).faces := Iff.rfl

theorem cellBoundaryComplex_space
    (hpoly : ∀ Q ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = Q) :
    (cellBoundaryComplex C n K hspace hcoh hinter hclosed P hPC hrank).space =
      intrinsicFrontier ℝ P := by
  rw [cellBoundaryComplex, coherentUnionComplex_space]
  obtain ⟨V, hV⟩ := hpoly P hPC
  have hconv : Convex ℝ P := by rw [← hV]; exact convex_convexHull ℝ _
  have hPclosed : IsClosed P := by
    rw [← hV]
    exact (V.finite_toSet.isCompact_convexHull ℝ).isClosed
  exact sUnion_properSupportingFaces_eq_intrinsicFrontier hconv hPclosed

theorem cellBoundaryComplex_finite_faces
    (hpoly : ∀ Q ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = Q)
    (hfinite : ∀ F ∈ rankTruncatedCells C n, (K F).faces.Finite) :
    (cellBoundaryComplex C n K hspace hcoh hinter hclosed P hPC hrank).faces.Finite := by
  unfold cellBoundaryComplex
  apply coherentUnionComplex_finite_faces
  · obtain ⟨V, hV⟩ := hpoly P hPC
    rw [← hV]
    exact finite_properSupportingFaces V
  · intro F hF
    exact hfinite F (properSupportingFaces_subset_rankTruncatedCells hclosed hPC hrank hF)

theorem cellBoundaryComplex_face_vertices_subset {s : Finset E}
    (hs : s ∈ (cellBoundaryComplex C n K hspace hcoh hinter hclosed P hPC hrank).faces) :
    (s : Set E) ⊆ P := by
  obtain ⟨F, hF, hsF⟩ := hs
  have hsvertices : (s : Set E) ⊆ F := by
    rw [← hspace F (properSupportingFaces_subset_rankTruncatedCells hclosed hPC hrank hF)]
    exact _root_.Geometry.SimplicialComplex.subset_space hsF
  exact hsvertices.trans hF.2.2.subset

theorem cellBoundaryComplex_restrict {F : Set E} (hF : F ∈ properSupportingFaces P) :
    restrictComplex (cellBoundaryComplex C n K hspace hcoh hinter hclosed P hPC hrank) F = K F :=
  coherentUnionComplex_restrict _ _ _ _ _ _ _ _ hF

/-- The boundary assembly has exactly the originally prescribed simplices
on the selected region. In the reverse direction the original containing
selected cell supplies a nonempty proper common face of the new cell. -/
theorem cellBoundaryComplex_prescribed_restrict
    {D : Set (Set E)} (hDC : D ⊆ C)
    (hDclosed : ∀ Q ∈ D, ∀ F, IsExposed ℝ Q F → F.Nonempty → F ∈ D)
    (B : _root_.Geometry.SimplicialComplex ℝ E)
    (hBsub : ∀ s ∈ B.faces, ∃ Q ∈ D, (s : Set E) ⊆ Q)
    (hpres : ∀ F ∈ rankTruncatedCells C n,
      restrictComplex (K F) (⋃₀ D) = restrictComplex B F)
    (hPD : P ∉ D) :
    restrictComplex (cellBoundaryComplex C n K hspace hcoh hinter hclosed P hPC hrank) (⋃₀ D) =
      restrictComplex B P := by
  ext s
  constructor
  · rintro ⟨⟨F, hF, hsF⟩, hsEnd⟩
    have hFlow := properSupportingFaces_subset_rankTruncatedCells hclosed hPC hrank hF
    have hsold : s ∈ (restrictComplex (K F) (⋃₀ D)).faces := ⟨hsF, hsEnd⟩
    rw [hpres F hFlow] at hsold
    exact ⟨hsold.1, fun x hx => hF.2.2.subset (hsold.2 hx)⟩
  · rintro ⟨hsB, hsP⟩
    obtain ⟨Q, hQD, hsQ⟩ := hBsub s hsB
    obtain ⟨x, hx⟩ := B.nonempty_of_mem_faces hsB
    have hne : (P ∩ Q).Nonempty := ⟨x, hsP hx, hsQ hx⟩
    obtain ⟨hPQ, hQP⟩ := hinter P hPC Q (hDC hQD)
    have hproper : P ∩ Q ≠ P := by
      intro heq
      have hHD : P ∩ Q ∈ D := hDclosed Q hQD (P ∩ Q) hQP hne
      exact hPD (heq ▸ hHD)
    have hHface : P ∩ Q ∈ properSupportingFaces P := ⟨hne, hproper, hPQ⟩
    have hHlow := properSupportingFaces_subset_rankTruncatedCells hclosed hPC hrank hHface
    have hsBH : s ∈ (restrictComplex B (P ∩ Q)).faces :=
      ⟨hsB, fun y hy => ⟨hsP hy, hsQ hy⟩⟩
    have hsKH : s ∈ (restrictComplex (K (P ∩ Q)) (⋃₀ D)).faces := by
      rw [hpres (P ∩ Q) hHlow]
      exact hsBH
    exact ⟨⟨P ∩ Q, hHface, hsKH.1⟩, fun y hy => ⟨Q, hQD, hsQ hy⟩⟩

end Boundary

end
end RitzMain.Geometry.Collar
