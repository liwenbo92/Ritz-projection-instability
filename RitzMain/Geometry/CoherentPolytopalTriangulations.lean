import RitzMain.Geometry.ExposedComplexGluing
import RitzMain.Geometry.FaceClosedPolytopalCover

/-!
Gluing and exact restrictions for a family of constructed cell triangulations.
Coherence means literal equality of restrictions to exposed cell faces. This
module derives the simplex intersection rule and the global geometric complex;
the rank induction constructing the local family is a separate theorem.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cellTriangulationsCoherent (C : Set (Set E))
    (K : Set E → _root_.Geometry.SimplicialComplex ℝ E) : Prop :=
  ∀ P ∈ C, ∀ F ∈ C, IsExposed ℝ P F → restrictComplex (K P) F = K F

theorem restrictComplex_empty (K : _root_.Geometry.SimplicialComplex ℝ E) :
    restrictComplex K ∅ = ⊥ := by
  ext s
  constructor
  · rintro ⟨hs, hs0⟩
    obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces hs
    exact (hs0 hx).elim
  · intro hs
    exact hs.elim

theorem cellTriangulationsCoherent_mono {C D : Set (Set E)}
    {K : Set E → _root_.Geometry.SimplicialComplex ℝ E}
    (hK : cellTriangulationsCoherent C K) (hDC : D ⊆ C) :
    cellTriangulationsCoherent D K :=
  fun P hP F hF hPF => hK P (hDC hP) F (hDC hF) hPF

/-- Actual common-cell restrictions produce cross-simplex compatibility.
Empty cell intersections are handled without an empty cell in the family. -/
theorem coherent_cell_complexes_inter {C : Set (Set E)}
    (K : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    (hspace : ∀ P ∈ C, (K P).space = P)
    (hcoh : cellTriangulationsCoherent C K)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    {P Q : Set E} (hPC : P ∈ C) (hQC : Q ∈ C)
    {s t : Finset E} (hs : s ∈ (K P).faces) (ht : t ∈ (K Q).faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  have hPQ := hinter P hPC Q hQC
  have hmatch : restrictComplex (K P) (P ∩ Q) = restrictComplex (K Q) (P ∩ Q) := by
    obtain he | hne := (P ∩ Q).eq_empty_or_nonempty
    · rw [he, restrictComplex_empty, restrictComplex_empty]
    · have hHC := hclosed P hPC (P ∩ Q) hPQ.1 hne
      exact (hcoh P hPC _ hHC hPQ.1).trans (hcoh Q hQC _ hHC hPQ.2).symm
  exact complex_inter_of_common_restriction (K P) (K Q)
    (by rw [hspace P hPC]) (by rw [hspace Q hQC]) hPQ.1 hPQ.2 hmatch hs ht

/-- The global complex on any subfamily is constructed from a coherent
larger family. The subfamily itself need not be closed under all faces. -/
def coherentUnionComplex (C D : Set (Set E)) (hDC : D ⊆ C)
    (K : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    (hspace : ∀ P ∈ C, (K P).space = P)
    (hcoh : cellTriangulationsCoherent C K)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  unionComplex D K (fun P hP Q hQ s hs t ht =>
    (coherent_cell_complexes_inter K hspace hcoh hinter hclosed (hDC hP) (hDC hQ) hs ht).subset)

theorem coherentUnionComplex_mem_faces (C D : Set (Set E)) (hDC : D ⊆ C)
    (K : Set E → _root_.Geometry.SimplicialComplex ℝ E) (hspace) (hcoh) (hinter) (hclosed)
    (s : Finset E) :
    s ∈ (coherentUnionComplex C D hDC K hspace hcoh hinter hclosed).faces ↔
      ∃ P ∈ D, s ∈ (K P).faces := Iff.rfl

theorem coherentUnionComplex_space (C D : Set (Set E)) (hDC : D ⊆ C)
    (K : Set E → _root_.Geometry.SimplicialComplex ℝ E) (hspace) (hcoh) (hinter) (hclosed) :
    (coherentUnionComplex C D hDC K hspace hcoh hinter hclosed).space = ⋃₀ D := by
  rw [coherentUnionComplex, unionComplex_space]
  calc
    (⋃ P ∈ D, (K P).space) = ⋃ P ∈ D, P := by
      apply iUnion_congr
      intro P
      apply iUnion_congr
      intro hP
      exact hspace P (hDC hP)
    _ = ⋃₀ D := by ext x; simp

theorem coherentUnionComplex_finite_faces (C D : Set (Set E)) (hDC : D ⊆ C)
    (K : Set E → _root_.Geometry.SimplicialComplex ℝ E) (hspace) (hcoh) (hinter) (hclosed)
    (hD : D.Finite) (hfinite : ∀ P ∈ D, (K P).faces.Finite) :
    (coherentUnionComplex C D hDC K hspace hcoh hinter hclosed).faces.Finite :=
  unionComplex_finite_faces _ _ _ hD hfinite

/-- Every selected cell keeps exactly its original local triangulation in
the glued complex. No extra simplex appears on a common exposed face. -/
theorem coherentUnionComplex_restrict (C D : Set (Set E)) (hDC : D ⊆ C)
    (K : Set E → _root_.Geometry.SimplicialComplex ℝ E) (hspace) (hcoh) (hinter) (hclosed)
    {F : Set E} (hFD : F ∈ D) :
    restrictComplex (coherentUnionComplex C D hDC K hspace hcoh hinter hclosed) F = K F := by
  ext s
  constructor
  · rintro ⟨⟨P, hPD, hs⟩, hsF⟩
    have hsP : (s : Set E) ⊆ P := by
      rw [← hspace P (hDC hPD)]
      exact _root_.Geometry.SimplicialComplex.subset_space hs
    obtain ⟨x, hx⟩ := (K P).nonempty_of_mem_faces hs
    have hne : (P ∩ F).Nonempty := ⟨x, hsP hx, hsF hx⟩
    have hPF := hinter P (hDC hPD) F (hDC hFD)
    have hHC := hclosed P (hDC hPD) (P ∩ F) hPF.1 hne
    have hscut : s ∈ (restrictComplex (K P) (P ∩ F)).faces :=
      ⟨hs, fun y hy => ⟨hsP hy, hsF hy⟩⟩
    rw [hcoh P (hDC hPD) _ hHC hPF.1] at hscut
    have hsFcut : s ∈ (restrictComplex (K F) (P ∩ F)).faces := by
      rw [hcoh F (hDC hFD) _ hHC hPF.2]
      exact hscut
    exact hsFcut.1
  · intro hs
    exact ⟨⟨F, hFD, hs⟩, by
      rw [← hspace F (hDC hFD)]
      exact _root_.Geometry.SimplicialComplex.subset_space hs⟩

/-- The genuine affine dimension is the induction rank of a nonempty cell. -/
def polytopalFaceRank (P : Set E) : ℕ := Module.finrank ℝ (affineSpan ℝ P).direction

theorem polytopalFaceRank_lt_of_proper_exposed [FiniteDimensional ℝ E]
    {P F : Set E} (hF : IsExposed ℝ P F) (hne : F.Nonempty) (hproper : F ≠ P) :
    polytopalFaceRank F < polytopalFaceRank P :=
  finrank_affineSpan_lt_of_nonempty_proper_exposed hF hne hproper

theorem polytopalFaceRank_le_of_exposed [FiniteDimensional ℝ E]
    {P F : Set E} (hF : IsExposed ℝ P F) (hne : F.Nonempty) :
    polytopalFaceRank F ≤ polytopalFaceRank P := by
  by_cases he : F = P
  · rw [he]
  · exact (polytopalFaceRank_lt_of_proper_exposed hF hne he).le

theorem polytopalFaceRank_le_ambient [FiniteDimensional ℝ E] (P : Set E) :
    polytopalFaceRank P ≤ Module.finrank ℝ E := Submodule.finrank_le _

end
end RitzMain.Geometry.Collar
