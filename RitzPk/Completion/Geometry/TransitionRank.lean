import RitzPk.Completion.Geometry.TransitionCone
import RitzMain.Geometry.PolytopalTriangulationInduction

set_option autoImplicit false
open Set RitzMain.Geometry.Collar
namespace RitzPk.Completion.Geometry.Transition
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem next_tagged
    (C D : Set (Set E)) (hDC : D ⊆ C) (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    (hDclosed : ∀ P ∈ D, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ D)
    (B : _root_.Geometry.SimplicialComplex ℝ E) (hBspace : B.space = ⋃₀ D)
    (hBfinite : B.faces.Finite) (hBsub : ∀ s ∈ B.faces, ∃ Q ∈ D, (s : Set E) ⊆ Q)
    (tag : E → Prop) (hc : ∀ P ∈ C, ∃ x ∈ intrinsicInterior ℝ P, tag x)
    (ht : ∀ s ∈ B.faces, ∀ x ∈ s, tag x)
    (n : ℕ) (K : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    (hspace : ∀ F ∈ rankTruncatedCells C n, (K F).space = F)
    (hfinite : ∀ F ∈ rankTruncatedCells C n, (K F).faces.Finite)
    (hcoh : cellTriangulationsCoherent (rankTruncatedCells C n) K)
    (hpres : ∀ F ∈ rankTruncatedCells C n,
      restrictComplex (K F) (⋃₀ D) = restrictComplex B F)
    (hvertices : ∀ F ∈ rankTruncatedCells C n, ∀ s ∈ (K F).faces, ∀ x ∈ s, tag x)
    (P : Set E) (hPC : P ∈ C) (hrank : polytopalFaceRank P = n) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space = P ∧ L.faces.Finite ∧
      (∀ F ∈ C, IsExposed ℝ P F → F ≠ P → restrictComplex L F = K F) ∧
      restrictComplex L (⋃₀ D) = restrictComplex B P ∧
      (∀ s ∈ L.faces, ∀ x ∈ s, tag x) := by
  classical
  have hconv : ∀ Q ∈ C, Convex ℝ Q := by
    intro Q hQ
    obtain ⟨V, hV⟩ := hpoly Q hQ
    rw [← hV]
    exact convex_convexHull ℝ _
  have hcompact : IsCompact P := by
    obtain ⟨V, hV⟩ := hpoly P hPC
    rw [← hV]
    exact V.finite_toSet.isCompact_convexHull ℝ
  by_cases hPD : P ∈ D
  · have hLP : (restrictComplex B P).space = P :=
      prescribed_cell_restrict_space B hconv hinter hDC hBspace hBsub hPD
    refine ⟨restrictComplex B P, hLP, restrictComplex_finite_faces B P hBfinite, ?_, ?_, fun s hs => ht s hs.1⟩
    · intro F hFC hPF hFP
      have hFD : F ∈ D := hDclosed P hPD F hPF (hne F hFC)
      have hFlow : F ∈ rankTruncatedCells C n := ⟨hFC, by
        have h := polytopalFaceRank_lt_of_proper_exposed hPF (hne F hFC) hFP
        simpa only [hrank] using h⟩
      have hKFEnd : (K F).space ⊆ ⋃₀ D := by
        rw [hspace F hFlow]
        exact fun x hx => ⟨F, hFD, hx⟩
      have hKFeq : K F = restrictComplex B F := by
        have h := hpres F hFlow
        rw [restrictComplex_eq_self_of_space_subset (K F) hKFEnd] at h
        exact h
      exact (restrictComplex_nested_of_subset B hPF.subset).trans hKFeq.symm
    · apply restrictComplex_eq_self_of_space_subset
      rw [hLP]
      exact fun x hx => ⟨P, hPD, hx⟩
  · let T := cellBoundaryComplex C n K hspace hcoh hinter hclosed P hPC (le_of_eq hrank)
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
    have hTtag : ∀ s ∈ T.faces, ∀ x ∈ s, tag x := by
      rintro s ⟨F,hF,hsF⟩
      exact hvertices F (properSupportingFaces_subset_rankTruncatedCells hclosed hPC
        (le_of_eq hrank) hF) s hsF
    obtain ⟨L,hLP,hLf,hcontains,hboundary,hrestrict,hvert⟩ :=
      cone_tagged P (hconv P hPC) (hne P hPC) hcompact T hTsub hTspace hTfinite
        tag (hc P hPC) hTtag
    refine ⟨L, hLP, hLf, ?_, ?_, hvert⟩
    · intro F hFC hPF hFP
      have hF : F ∈ properSupportingFaces P := ⟨hne F hFC, hFP, hPF⟩
      exact (hrestrict F (proper_exposed_subset_intrinsicFrontier hPF hFP)).trans
        (cellBoundaryComplex_restrict C n K hspace hcoh hinter hclosed P hPC
          (le_of_eq hrank) hF)
    · have hcontact : P ∩ ⋃₀ D ⊆ intrinsicFrontier ℝ P :=
        unselected_cell_inter_prescribed_union_subset_intrinsicFrontier hinter hDC
          (fun Q hQ F hFn hQF => hDclosed Q hQ F hQF hFn) hPC hPD
      calc
        restrictComplex L (⋃₀ D) = restrictComplex T (⋃₀ D) := by
          ext s
          constructor
          · rintro ⟨hsL, hsEnd⟩
            have hsP : (s : Set E) ⊆ P := by
              rw [← hLP]
              exact _root_.Geometry.SimplicialComplex.subset_space hsL
            have hsfront : (s : Set E) ⊆ intrinsicFrontier ℝ P :=
              fun x hx => hcontact ⟨hsP hx, hsEnd hx⟩
            exact ⟨(hboundary s).mp ⟨hsL, hsfront⟩, hsEnd⟩
          · rintro ⟨hsT, hsEnd⟩
            exact ⟨hcontains s hsT, hsEnd⟩
        _ = restrictComplex B P :=
          cellBoundaryComplex_prescribed_restrict C n K hspace hcoh hinter hclosed P hPC
            (le_of_eq hrank) hDC hDclosed B hBsub hpres hPD

section Construction

variable (C D : Set (Set E)) (hDC : D ⊆ C) (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    (hDclosed : ∀ P ∈ D, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ D)
    (B : _root_.Geometry.SimplicialComplex ℝ E) (hBspace : B.space = ⋃₀ D)
    (hBfinite : B.faces.Finite) (hBsub : ∀ s ∈ B.faces, ∃ Q ∈ D, (s : Set E) ⊆ Q)
    (tag : E → Prop) (hc : ∀ P ∈ C, ∃ x ∈ intrinsicInterior ℝ P, tag x)
    (ht : ∀ s ∈ B.faces, ∀ x ∈ s, tag x)

include hDC hne hpoly hinter hclosed hDclosed hBspace hBfinite hBsub hc ht

/-- Actual existence at every finite rank, including the empty rank-zero
range. The new local complexes are constructed before coherence is extended. -/
theorem rank_tagged (n : ℕ) :
    ∃ K : Set E → _root_.Geometry.SimplicialComplex ℝ E,
      (∀ P ∈ rankTruncatedCells C n, (K P).space = P) ∧
      (∀ P ∈ rankTruncatedCells C n, (K P).faces.Finite) ∧
      cellTriangulationsCoherent (rankTruncatedCells C n) K ∧
      (∀ P ∈ rankTruncatedCells C n,
        restrictComplex (K P) (⋃₀ D) = restrictComplex B P) ∧
      (∀ P ∈ rankTruncatedCells C n, ∀ s ∈ (K P).faces, ∀ x ∈ s, tag x) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => ⊥, ?_, ?_, ?_, ?_, ?_⟩
    · intro P hP
      exact False.elim (Nat.not_lt_zero _ hP.2)
    · intro P hP
      exact False.elim (Nat.not_lt_zero _ hP.2)
    · intro P hP
      exact False.elim (Nat.not_lt_zero _ hP.2)
    · intro P hP
      exact False.elim (Nat.not_lt_zero _ hP.2)
    · intro P hP
      exact False.elim (Nat.not_lt_zero _ hP.2)
  | succ n ih =>
    obtain ⟨K, hspace, hfinite, hcoh, hpres, htag⟩ := ih
    have hlocal : ∀ P ∈ C, polytopalFaceRank P = n →
        ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
          L.space = P ∧ L.faces.Finite ∧
          (∀ F ∈ C, IsExposed ℝ P F → F ≠ P → restrictComplex L F = K F) ∧
          restrictComplex L (⋃₀ D) = restrictComplex B P ∧
          (∀ s ∈ L.faces, ∀ x ∈ s, tag x) := by
      intro P hPC hrank
      exact next_tagged C D hDC hne hpoly hinter hclosed hDclosed
        B hBspace hBfinite hBsub tag hc ht n K hspace hfinite hcoh hpres htag P hPC hrank
    let L : Set E → _root_.Geometry.SimplicialComplex ℝ E := fun P =>
      if h : P ∈ C ∧ polytopalFaceRank P = n then
        Classical.choose (hlocal P h.1 h.2) else ⊥
    have hL : ∀ P ∈ C, polytopalFaceRank P = n →
        (L P).space = P ∧ (L P).faces.Finite ∧
        (∀ F ∈ C, IsExposed ℝ P F → F ≠ P → restrictComplex (L P) F = K F) ∧
        restrictComplex (L P) (⋃₀ D) = restrictComplex B P ∧
        (∀ s ∈ (L P).faces, ∀ x ∈ s, tag x) := by
      intro P hPC hrank
      dsimp only [L]
      rw [dif_pos ⟨hPC, hrank⟩]
      exact Classical.choose_spec (hlocal P hPC hrank)
    refine ⟨rankExtendFamily n K L, ?_, ?_, ?_, ?_, ?_⟩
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
        (fun Q hQ hr => (hL Q hQ hr).2.2.1)
    · intro P hP
      exact rankExtendFamily_restrict_region n K L B (⋃₀ D)
        (fun Q hQ hr => hpres Q ⟨hQ, hr⟩)
        (fun Q hQ hr => (hL Q hQ hr).2.2.2.1) P hP.1 hP.2
    · intro P hP
      by_cases h : polytopalFaceRank P < n
      · rw [rankExtendFamily_old n K L h]
        exact htag P ⟨hP.1,h⟩
      · have he : polytopalFaceRank P = n := (Nat.le_of_lt_succ hP.2).antisymm (le_of_not_gt h)
        rw [rankExtendFamily_new n K L he]
        exact (hL P hP.1 he).2.2.2.2

/-- All cells are reached after the actual ambient dimension plus one
rank stages. The resulting local complexes are genuinely coherent. -/
theorem coherent_tagged :
    ∃ K : Set E → _root_.Geometry.SimplicialComplex ℝ E,
      (∀ P ∈ C, (K P).space = P) ∧
      (∀ P ∈ C, (K P).faces.Finite) ∧ cellTriangulationsCoherent C K ∧
      (∀ P ∈ C, restrictComplex (K P) (⋃₀ D) = restrictComplex B P) ∧
      (∀ P ∈ C, ∀ s ∈ (K P).faces, ∀ x ∈ s, tag x) := by
  obtain ⟨K, hspace, hfinite, hcoh, hpres, htag⟩ :=
    rank_tagged C D hDC hne hpoly hinter hclosed hDclosed B
      hBspace hBfinite hBsub tag hc ht (Module.finrank ℝ E + 1)
  have hlow : ∀ P ∈ C, P ∈ rankTruncatedCells C (Module.finrank ℝ E + 1) := by
    intro P hP
    exact ⟨hP, (polytopalFaceRank_le_ambient P).trans_lt (Nat.lt_succ_self _)⟩
  exact ⟨K, fun P hP => hspace P (hlow P hP), fun P hP => hfinite P (hlow P hP),
    fun P hP F hF hPF => hcoh P (hlow P hP) F (hlow F hF) hPF,
    fun P hP => hpres P (hlow P hP),fun P hP => htag P (hlow P hP)⟩

/-- An actual finite geometric triangulation, with literal preservation of
the originally supplied prescribed complex and exact coverage on every cell.
Only structural polytopal-cell and original prescribed-complex data are inputs. -/
theorem triangulate_tagged (hCfinite : C.Finite) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space = ⋃₀ C ∧ L.faces.Finite ∧ restrictComplex L (⋃₀ D) = B ∧
      (∀ P ∈ C, (restrictComplex L P).space = P) ∧
      (∀ s ∈ L.faces, ∃ P ∈ C, (s : Set E) ⊆ P) ∧
      (∀ s ∈ L.faces, ∀ x ∈ s, tag x) := by
  obtain ⟨K, hspace, hfinite, hcoh, hpres, htag⟩ :=
    coherent_tagged C D hDC hne hpoly hinter hclosed hDclosed B
      hBspace hBfinite hBsub tag hc ht
  let L := coherentUnionComplex C C (Subset.refl C) K hspace hcoh hinter hclosed
  have hLspace : L.space = ⋃₀ C :=
    coherentUnionComplex_space C C (Subset.refl C) K hspace hcoh hinter hclosed
  have hLfinite : L.faces.Finite :=
    coherentUnionComplex_finite_faces C C (Subset.refl C) K hspace hcoh hinter hclosed
      hCfinite hfinite
  refine ⟨L, hLspace, hLfinite, ?_, ?_, ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨⟨P, hPC, hsK⟩, hsEnd⟩
      have hs : s ∈ (restrictComplex (K P) (⋃₀ D)).faces := ⟨hsK, hsEnd⟩
      rw [hpres P hPC] at hs
      exact hs.1
    · intro hsB
      obtain ⟨P, hPD, hsP⟩ := hBsub s hsB
      have hs : s ∈ (restrictComplex (K P) (⋃₀ D)).faces := by
        rw [hpres P (hDC hPD)]
        exact ⟨hsB, hsP⟩
      exact ⟨⟨P, hDC hPD, hs.1⟩, by
        rw [← hBspace]
        exact _root_.Geometry.SimplicialComplex.subset_space hsB⟩
  · intro P hPC
    rw [coherentUnionComplex_restrict C C (Subset.refl C) K hspace hcoh hinter hclosed hPC]
    exact hspace P hPC
  · rintro s ⟨P, hPC, hs⟩
    refine ⟨P, hPC, ?_⟩
    rw [← hspace P hPC]
    exact _root_.Geometry.SimplicialComplex.subset_space hs
  · rintro s ⟨P,hP,hs⟩
    exact htag P hP s hs

end Construction

end
end RitzPk.Completion.Geometry.Transition
