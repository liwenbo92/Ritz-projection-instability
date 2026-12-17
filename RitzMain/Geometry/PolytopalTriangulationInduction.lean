import RitzMain.Geometry.PrescribedCellExtension
import RitzMain.Geometry.RankTriangulationStep

/-!
Constructive existence of a finite geometric triangulation extending a given
prescribed subcomplex of a finite face-closed polytopal cell family.

The induction starts with the empty rank range. At each rank every new local
complex is supplied by the checked prescribed restriction or actual relative
cone construction. No new-rank triangulation, boundary cover, compatibility or
preservation oracle is a hypothesis of the existence endpoints.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Construction

variable (C D : Set (Set E)) (hDC : D ⊆ C) (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    (hDclosed : ∀ P ∈ D, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ D)
    (B : _root_.Geometry.SimplicialComplex ℝ E) (hBspace : B.space = ⋃₀ D)
    (hBfinite : B.faces.Finite) (hBsub : ∀ s ∈ B.faces, ∃ Q ∈ D, (s : Set E) ⊆ Q)

include hDC hne hpoly hinter hclosed hDclosed hBspace hBfinite hBsub

/-- Actual existence at every finite rank, including the empty rank-zero
range. The new local complexes are constructed before coherence is extended. -/
theorem exists_rank_prescribed_cell_family (n : ℕ) :
    ∃ K : Set E → _root_.Geometry.SimplicialComplex ℝ E,
      (∀ P ∈ rankTruncatedCells C n, (K P).space = P) ∧
      (∀ P ∈ rankTruncatedCells C n, (K P).faces.Finite) ∧
      cellTriangulationsCoherent (rankTruncatedCells C n) K ∧
      (∀ P ∈ rankTruncatedCells C n,
        restrictComplex (K P) (⋃₀ D) = restrictComplex B P) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => ⊥, ?_, ?_, ?_, ?_⟩
    · intro P hP
      exact False.elim (Nat.not_lt_zero _ hP.2)
    · intro P hP
      exact False.elim (Nat.not_lt_zero _ hP.2)
    · intro P hP
      exact False.elim (Nat.not_lt_zero _ hP.2)
    · intro P hP
      exact False.elim (Nat.not_lt_zero _ hP.2)
  | succ n ih =>
    obtain ⟨K, hspace, hfinite, hcoh, hpres⟩ := ih
    have hlocal : ∀ P ∈ C, polytopalFaceRank P = n →
        ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
          L.space = P ∧ L.faces.Finite ∧
          (∀ F ∈ C, IsExposed ℝ P F → F ≠ P → restrictComplex L F = K F) ∧
          restrictComplex L (⋃₀ D) = restrictComplex B P := by
      intro P hPC hrank
      exact exists_next_prescribed_cell_triangulation C D hDC hne hpoly hinter hclosed hDclosed
        B hBspace hBfinite hBsub n K hspace hfinite hcoh hpres P hPC hrank
    let L : Set E → _root_.Geometry.SimplicialComplex ℝ E := fun P =>
      if h : P ∈ C ∧ polytopalFaceRank P = n then
        Classical.choose (hlocal P h.1 h.2) else ⊥
    have hL : ∀ P ∈ C, polytopalFaceRank P = n →
        (L P).space = P ∧ (L P).faces.Finite ∧
        (∀ F ∈ C, IsExposed ℝ P F → F ≠ P → restrictComplex (L P) F = K F) ∧
        restrictComplex (L P) (⋃₀ D) = restrictComplex B P := by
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
        (fun Q hQ hr => (hL Q hQ hr).2.2.1)
    · intro P hP
      exact rankExtendFamily_restrict_region n K L B (⋃₀ D)
        (fun Q hQ hr => hpres Q ⟨hQ, hr⟩)
        (fun Q hQ hr => (hL Q hQ hr).2.2.2) P hP.1 hP.2

/-- All cells are reached after the actual ambient dimension plus one
rank stages. The resulting local complexes are genuinely coherent. -/
theorem exists_coherent_prescribed_cell_family :
    ∃ K : Set E → _root_.Geometry.SimplicialComplex ℝ E,
      (∀ P ∈ C, (K P).space = P) ∧
      (∀ P ∈ C, (K P).faces.Finite) ∧ cellTriangulationsCoherent C K ∧
      (∀ P ∈ C, restrictComplex (K P) (⋃₀ D) = restrictComplex B P) := by
  obtain ⟨K, hspace, hfinite, hcoh, hpres⟩ :=
    exists_rank_prescribed_cell_family C D hDC hne hpoly hinter hclosed hDclosed B
      hBspace hBfinite hBsub (Module.finrank ℝ E + 1)
  have hlow : ∀ P ∈ C, P ∈ rankTruncatedCells C (Module.finrank ℝ E + 1) := by
    intro P hP
    exact ⟨hP, (polytopalFaceRank_le_ambient P).trans_lt (Nat.lt_succ_self _)⟩
  exact ⟨K, fun P hP => hspace P (hlow P hP), fun P hP => hfinite P (hlow P hP),
    fun P hP F hF hPF => hcoh P (hlow P hP) F (hlow F hF) hPF,
    fun P hP => hpres P (hlow P hP)⟩

/-- An actual finite geometric triangulation, with literal preservation of
the originally supplied prescribed complex and exact coverage on every cell.
Only structural polytopal-cell and original prescribed-complex data are inputs. -/
theorem exists_prescribed_polytopal_triangulation (hCfinite : C.Finite) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space = ⋃₀ C ∧ L.faces.Finite ∧ restrictComplex L (⋃₀ D) = B ∧
      (∀ P ∈ C, (restrictComplex L P).space = P) ∧
      (∀ s ∈ L.faces, ∃ P ∈ C, (s : Set E) ⊆ P) := by
  obtain ⟨K, hspace, hfinite, hcoh, hpres⟩ :=
    exists_coherent_prescribed_cell_family C D hDC hne hpoly hinter hclosed hDclosed B
      hBspace hBfinite hBsub
  let L := coherentUnionComplex C C (Subset.refl C) K hspace hcoh hinter hclosed
  have hLspace : L.space = ⋃₀ C :=
    coherentUnionComplex_space C C (Subset.refl C) K hspace hcoh hinter hclosed
  have hLfinite : L.faces.Finite :=
    coherentUnionComplex_finite_faces C C (Subset.refl C) K hspace hcoh hinter hclosed
      hCfinite hfinite
  refine ⟨L, hLspace, hLfinite, ?_, ?_, ?_⟩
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

end Construction

end
end RitzMain.Geometry.Collar
