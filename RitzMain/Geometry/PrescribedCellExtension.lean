import RitzMain.Geometry.CellBoundaryTriangulation
import RitzMain.Geometry.RelativeConeSimplicialComplex

/-!
The actual local step in prescribed-cell triangulation. A selected cell uses
the literal restriction of the given complex. Every other cell uses the
constructed boundary complex and the checked relative cone. Lower-face and
prescribed-region equalities are proved outputs, not local-extension inputs.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_next_prescribed_cell_triangulation
    (C D : Set (Set E)) (hDC : D ⊆ C) (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    (hDclosed : ∀ P ∈ D, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ D)
    (B : _root_.Geometry.SimplicialComplex ℝ E) (hBspace : B.space = ⋃₀ D)
    (hBfinite : B.faces.Finite) (hBsub : ∀ s ∈ B.faces, ∃ Q ∈ D, (s : Set E) ⊆ Q)
    (n : ℕ) (K : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    (hspace : ∀ F ∈ rankTruncatedCells C n, (K F).space = F)
    (hfinite : ∀ F ∈ rankTruncatedCells C n, (K F).faces.Finite)
    (hcoh : cellTriangulationsCoherent (rankTruncatedCells C n) K)
    (hpres : ∀ F ∈ rankTruncatedCells C n,
      restrictComplex (K F) (⋃₀ D) = restrictComplex B F)
    (P : Set E) (hPC : P ∈ C) (hrank : polytopalFaceRank P = n) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space = P ∧ L.faces.Finite ∧
      (∀ F ∈ C, IsExposed ℝ P F → F ≠ P → restrictComplex L F = K F) ∧
      restrictComplex L (⋃₀ D) = restrictComplex B P := by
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
    refine ⟨restrictComplex B P, hLP, restrictComplex_finite_faces B P hBfinite, ?_, ?_⟩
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
    obtain ⟨L, hLP, hLf, hcontains, hboundary, hrestrict⟩ :=
      exists_relative_cone_complex P (hconv P hPC) (hne P hPC) hcompact T hTsub hTspace hTfinite
    refine ⟨L, hLP, hLf, ?_, ?_⟩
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

end
end RitzMain.Geometry.Collar
