import RitzMain.Realization.AnchoredRelativeCone
import RitzMain.Geometry.PolytopalTriangulationInduction

/-! Rank induction for coherent polytopal coning with prescribed centers. -/

set_option autoImplicit false
open Set
open scoped Classical
noncomputable section

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Complex" => _root_.Geometry.SimplicialComplex ℝ E

/-- Actual finite faces are the images of chains of nonempty subfaces in a
cell. Every cone apex is the supplied physical center. -/
def HasCellCenterFlag (C : Set (Set E)) (c : Set E → E) (P : Set E) (s : Finset E) : Prop :=
  ∃ A : Finset (Set E), A.Nonempty ∧
    (∀ Q ∈ A, Q ∈ C ∧ Q ⊆ P) ∧
    (∀ Q ∈ A, ∀ F ∈ A, Q ≠ F → Q ⊂ F ∨ F ⊂ Q) ∧ A.image c = s

set_option maxHeartbeats 1200000 in
/-- The rank step uses the checked relative cone at the prescribed point.
The previous boundary faces are literal and every new face has a chain. -/
theorem exists_next_centerFlag_cell_triangulation
    (C : Set (Set E)) (c : Set E → E)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C, IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    (n : ℕ) (K : Set E → Complex)
    (hspace : ∀ P ∈ rankTruncatedCells C n, (K P).space = P)
    (hfinite : ∀ P ∈ rankTruncatedCells C n, (K P).faces.Finite)
    (hcoh : cellTriangulationsCoherent (rankTruncatedCells C n) K)
    (hFlags : ∀ P ∈ rankTruncatedCells C n, ∀ s ∈ (K P).faces, HasCellCenterFlag C c P s)
    (P : Set E) (hPC : P ∈ C) (hrank : polytopalFaceRank P = n)
    (hc : c P ∈ intrinsicInterior ℝ P) :
    ∃ L : Complex, L.space = P ∧ L.faces.Finite ∧
      (∀ F ∈ C, IsExposed ℝ P F → F ≠ P → F.Nonempty → restrictComplex L F = K F) ∧
      ∀ s ∈ L.faces, HasCellCenterFlag C c P s := by
  let T := cellBoundaryComplex C n K hspace hcoh hinter hclosed P hPC (le_of_eq hrank)
  have hTspace : T.space = intrinsicFrontier ℝ P :=
    cellBoundaryComplex_space C n K hspace hcoh hinter hclosed P hPC (le_of_eq hrank) hpoly
  have hTfinite : T.faces.Finite :=
    cellBoundaryComplex_finite_faces C n K hspace hcoh hinter hclosed P hPC
      (le_of_eq hrank) hpoly hfinite
  have hTsub : boundaryFacesSubordinate P T := by
    intro s hs
    obtain ⟨F, hF, hsF⟩ := hs
    refine ⟨F, hF, ?_⟩
    rw [← hspace F (properSupportingFaces_subset_rankTruncatedCells hclosed hPC
      (le_of_eq hrank) hF)]
    exact _root_.Geometry.SimplicialComplex.subset_space hsF
  have hgeom : Convex ℝ P ∧ IsCompact P := by
    obtain ⟨V, hV⟩ := hpoly P hPC
    rw [← hV]
    exact ⟨convex_convexHull ℝ _, V.finite_toSet.isCompact_convexHull ℝ⟩
  obtain ⟨L, hLspace, hLfinite, hLrestrict, hLfaces⟩ :=
    exists_relative_cone_at P hgeom.1 hgeom.2 (c P) hc T hTsub hTspace hTfinite
  refine ⟨L, hLspace, hLfinite, ?_, ?_⟩
  · intro F _hFC hPF hFP hFne
    have hF : F ∈ properSupportingFaces P := ⟨hFne, hFP, hPF⟩
    have hFB := proper_exposed_subset_intrinsicFrontier hPF hFP
    calc
      _ = restrictComplex (restrictComplex L (intrinsicFrontier ℝ P)) F :=
        (restrictComplex_nested_of_subset L hFB).symm
      _ = restrictComplex T F := by rw [hLrestrict]
      _ = K F := cellBoundaryComplex_restrict C n K hspace hcoh hinter hclosed P hPC (le_of_eq hrank) hF
  · intro s hs
    rcases hLfaces s hs with he | ⟨t, ht, hst⟩
    · refine ⟨{P}, Finset.singleton_nonempty _, ?_, ?_, ?_⟩
      · intro Q hQ
        rw [Finset.mem_singleton.mp hQ]
        exact ⟨hPC, Subset.refl _⟩
      · intro Q hQ F hF hne
        exact False.elim (hne ((Finset.mem_singleton.mp hQ).trans (Finset.mem_singleton.mp hF).symm))
      · rw [Finset.image_singleton, he]
    · obtain ⟨F, hF, htF⟩ := ht
      obtain ⟨A, _hA, hAC, hChain, hImage⟩ := hFlags F
        (properSupportingFaces_subset_rankTruncatedCells hclosed hPC (le_of_eq hrank) hF) t htF
      have hFlt : F ⊂ P := lt_of_le_of_ne hF.2.2.subset hF.2.1
      have hA' : ∀ Q ∈ A, Q ⊂ P := fun Q hQ => lt_of_le_of_lt (hAC Q hQ).2 hFlt
      have hsub : s ⊆ (insert P A).image c := by
        rw [Finset.image_insert, hImage]
        exact hst
      obtain ⟨U, hU, hUi⟩ := Finset.subset_image_iff.mp hsub
      have hUne : U.Nonempty := by
        obtain ⟨x, hx⟩ := L.nonempty_of_mem_faces hs
        rw [← hUi] at hx
        obtain ⟨Q, hQ, _⟩ := Finset.mem_image.mp hx
        exact ⟨Q, hQ⟩
      refine ⟨U, hUne, ?_, ?_, hUi⟩
      · intro Q hQ
        rcases Finset.mem_insert.mp (hU hQ) with rfl | hQA
        · exact ⟨hPC, Subset.refl _⟩
        · exact ⟨(hAC Q hQA).1, (hA' Q hQA).le⟩
      · intro Q hQ W hW hne
        rcases Finset.mem_insert.mp (hU hQ) with rfl | hQA
        · rcases Finset.mem_insert.mp (hU hW) with rfl | hWA
          · exact False.elim (hne rfl)
          · exact Or.inr (hA' W hWA)
        · rcases Finset.mem_insert.mp (hU hW) with rfl | hWA
          · exact Or.inl (hA' Q hQA)
          · exact hChain Q hQA W hWA hne

set_option maxHeartbeats 1600000 in
theorem exists_rank_centerFlag_cell_family
    (C : Set (Set E)) (c : Set E → E)
    (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C, IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    (hc : ∀ P ∈ C, c P ∈ intrinsicInterior ℝ P) (n : ℕ) :
    ∃ K : Set E → Complex,
      (∀ P ∈ rankTruncatedCells C n, (K P).space = P) ∧
      (∀ P ∈ rankTruncatedCells C n, (K P).faces.Finite) ∧
      cellTriangulationsCoherent (rankTruncatedCells C n) K ∧
      (∀ P ∈ rankTruncatedCells C n, ∀ s ∈ (K P).faces, HasCellCenterFlag C c P s) := by
  induction n with
  | zero =>
    refine ⟨fun _ => ⊥, ?_, ?_, ?_, ?_⟩
    · exact fun _ hP => False.elim (Nat.not_lt_zero _ hP.2)
    · exact fun _ hP => False.elim (Nat.not_lt_zero _ hP.2)
    · exact fun _ hP => False.elim (Nat.not_lt_zero _ hP.2)
    · exact fun _ hP => False.elim (Nat.not_lt_zero _ hP.2)
  | succ n ih =>
    obtain ⟨K, hspace, hfinite, hcoh, hFlags⟩ := ih
    have hlocal : ∀ P ∈ C, polytopalFaceRank P = n →
        ∃ L : Complex, L.space = P ∧ L.faces.Finite ∧
          (∀ F ∈ C, IsExposed ℝ P F → F ≠ P → F.Nonempty → restrictComplex L F = K F) ∧
          ∀ s ∈ L.faces, HasCellCenterFlag C c P s := by
      intro P hPC hrank
      exact exists_next_centerFlag_cell_triangulation C c hpoly hinter hclosed n K hspace hfinite
        hcoh hFlags P hPC hrank (hc P hPC)
    let L : Set E → Complex := fun P =>
      if h : P ∈ C ∧ polytopalFaceRank P = n then Classical.choose (hlocal P h.1 h.2) else ⊥
    have hL : ∀ P ∈ C, polytopalFaceRank P = n →
        (L P).space = P ∧ (L P).faces.Finite ∧
          (∀ F ∈ C, IsExposed ℝ P F → F ≠ P → F.Nonempty → restrictComplex (L P) F = K F) ∧
          ∀ s ∈ (L P).faces, HasCellCenterFlag C c P s := by
      intro P hPC hrank
      dsimp only [L]
      rw [dif_pos ⟨hPC, hrank⟩]
      exact Classical.choose_spec (hlocal P hPC hrank)
    refine ⟨rankExtendFamily n K L, ?_, ?_, ?_, ?_⟩
    · intro P hP
      exact rankExtendFamily_space n K L
        (fun Q hQ hr => hspace Q ⟨hQ, hr⟩)
        (fun Q hQ hr => (hL Q hQ hr).1) P hP.1 hP.2
    · intro P hP
      exact rankExtendFamily_finite n K L
        (fun Q hQ hr => hfinite Q ⟨hQ, hr⟩)
        (fun Q hQ hr => (hL Q hQ hr).2.1) P hP.1 hP.2
    · exact rankExtendFamily_coherent n K L hne hcoh
        (fun Q hQ hr => (hL Q hQ hr).1)
        (fun Q hQ hr F hF hQF hneF => (hL Q hQ hr).2.2.1 F hF hQF hneF (hne F hF))
    · intro P hP s hs
      by_cases hold : polytopalFaceRank P < n
      · rw [rankExtendFamily_old n K L hold] at hs
        exact hFlags P ⟨hP.1, hold⟩ s hs
      · have he : polytopalFaceRank P = n := by have := hP.2; omega
        rw [rankExtendFamily_new n K L he] at hs
        exact (hL P hP.1 he).2.2.2 s hs

/-- Finite coherent triangulation using the supplied physical centers.
The actual restriction covers each polytopal cell, and every simplex carries
an actual flag of the prescribed centers in some original cell. -/
theorem exists_polytopal_centerFlag_triangulation
    (C : Set (Set E)) (c : Set E → E) (hC : C.Finite)
    (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C, IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    (hc : ∀ P ∈ C, c P ∈ intrinsicInterior ℝ P) :
    ∃ L : Complex, L.space = ⋃₀ C ∧ L.faces.Finite ∧
      (∀ P ∈ C, (restrictComplex L P).space = P) ∧
      ∀ s ∈ L.faces, ∃ P ∈ C, HasCellCenterFlag C c P s := by
  obtain ⟨K, hspace, hfinite, hcoh, hFlags⟩ :=
    exists_rank_centerFlag_cell_family C c hne hpoly hinter hclosed hc (Module.finrank ℝ E + 1)
  have hlow : ∀ P ∈ C, P ∈ rankTruncatedCells C (Module.finrank ℝ E + 1) := by
    intro P hP
    exact ⟨hP, (polytopalFaceRank_le_ambient P).trans_lt (Nat.lt_succ_self _)⟩
  have hKspace : ∀ P ∈ C, (K P).space = P := fun P hP => hspace P (hlow P hP)
  have hKcoh : cellTriangulationsCoherent C K := fun P hP F hF hPF => hcoh P (hlow P hP) F (hlow F hF) hPF
  let L := coherentUnionComplex C C (Subset.refl C) K hKspace hKcoh hinter hclosed
  refine ⟨L, coherentUnionComplex_space C C (Subset.refl C) K hKspace hKcoh hinter hclosed,
    coherentUnionComplex_finite_faces C C (Subset.refl C) K hKspace hKcoh hinter hclosed hC
      (fun P hP => hfinite P (hlow P hP)), ?_, ?_⟩
  · intro P hP
    rw [coherentUnionComplex_restrict C C (Subset.refl C) K hKspace hKcoh hinter hclosed hP]
    exact hKspace P hP
  · rintro s ⟨P, hP, hs⟩
    exact ⟨P, hP, hFlags P (hlow P hP) s hs⟩

end RitzMain.Geometry.SmoothCut
