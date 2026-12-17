import RitzMain.Geometry.CoherentPolytopalTriangulations
import RitzMain.Geometry.PrescribedSubcomplex

/-!
A rank extension step for actual coherent cell complexes. New cells of equal
affine dimension cannot be distinct exposed subfaces of each other. Hence
coherence at the next rank follows from the proved lower-face restrictions of
the newly constructed cells. The local complexes themselves are constructed
by the subsequent boundary/coning induction, not asserted to exist here.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def rankExtendFamily (n : ℕ)
    (K L : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    (P : Set E) : _root_.Geometry.SimplicialComplex ℝ E :=
  if polytopalFaceRank P < n then K P else L P

theorem rankExtendFamily_old (n : ℕ)
    (K L : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    {P : Set E} (hP : polytopalFaceRank P < n) : rankExtendFamily n K L P = K P := by
  simp only [rankExtendFamily, if_pos hP]

theorem rankExtendFamily_new (n : ℕ)
    (K L : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    {P : Set E} (hP : polytopalFaceRank P = n) : rankExtendFamily n K L P = L P := by
  simp only [rankExtendFamily, hP, lt_self_iff_false, if_false]

theorem rankExtendFamily_space {C : Set (Set E)} (n : ℕ)
    (K L : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    (hold : ∀ P ∈ C, polytopalFaceRank P < n → (K P).space = P)
    (hnew : ∀ P ∈ C, polytopalFaceRank P = n → (L P).space = P) :
    ∀ P ∈ C, polytopalFaceRank P < n + 1 → (rankExtendFamily n K L P).space = P := by
  intro P hPC hPr
  by_cases hP : polytopalFaceRank P < n
  · rw [rankExtendFamily_old n K L hP]
    exact hold P hPC hP
  · have he : polytopalFaceRank P = n := by omega
    rw [rankExtendFamily_new n K L he]
    exact hnew P hPC he

theorem rankExtendFamily_finite {C : Set (Set E)} (n : ℕ)
    (K L : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    (hold : ∀ P ∈ C, polytopalFaceRank P < n → (K P).faces.Finite)
    (hnew : ∀ P ∈ C, polytopalFaceRank P = n → (L P).faces.Finite) :
    ∀ P ∈ C, polytopalFaceRank P < n + 1 → (rankExtendFamily n K L P).faces.Finite := by
  intro P hPC hPr
  by_cases hP : polytopalFaceRank P < n
  · rw [rankExtendFamily_old n K L hP]
    exact hold P hPC hP
  · have he : polytopalFaceRank P = n := by omega
    rw [rankExtendFamily_new n K L he]
    exact hnew P hPC he

theorem rankExtendFamily_coherent {C : Set (Set E)} (n : ℕ)
    (K L : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    (hne : ∀ P ∈ C, P.Nonempty)
    (hold : cellTriangulationsCoherent {P ∈ C | polytopalFaceRank P < n} K)
    (hnewspace : ∀ P ∈ C, polytopalFaceRank P = n → (L P).space = P)
    (hnewface : ∀ P ∈ C, polytopalFaceRank P = n → ∀ F ∈ C,
      IsExposed ℝ P F → F ≠ P → restrictComplex (L P) F = K F) :
    cellTriangulationsCoherent {P ∈ C | polytopalFaceRank P < n + 1}
      (rankExtendFamily n K L) := by
  intro P hP F hF hPF
  by_cases hPr : polytopalFaceRank P < n
  · have hFr : polytopalFaceRank F < n :=
      (polytopalFaceRank_le_of_exposed hPF (hne F hF.1)).trans_lt hPr
    rw [rankExtendFamily_old n K L hPr, rankExtendFamily_old n K L hFr]
    exact hold P ⟨hP.1, hPr⟩ F ⟨hF.1, hFr⟩ hPF
  · have hPe : polytopalFaceRank P = n := by have := hP.2; omega
    by_cases hFP : F = P
    · subst F
      rw [rankExtendFamily_new n K L hPe]
      exact restrictComplex_eq_self_of_space_subset (L P) (by rw [hnewspace P hP.1 hPe])
    · have hFr : polytopalFaceRank F < n := by
        have hf := polytopalFaceRank_lt_of_proper_exposed hPF (hne F hF.1) hFP
        simpa only [hPe] using hf
      rw [rankExtendFamily_new n K L hPe, rankExtendFamily_old n K L hFr]
      exact hnewface P hP.1 hPe F hF.1 hPF hFP

theorem rankExtendFamily_restrict_region {C : Set (Set E)} (n : ℕ)
    (K L : Set E → _root_.Geometry.SimplicialComplex ℝ E)
    (B : _root_.Geometry.SimplicialComplex ℝ E) (R : Set E)
    (hold : ∀ P ∈ C, polytopalFaceRank P < n → restrictComplex (K P) R = restrictComplex B P)
    (hnew : ∀ P ∈ C, polytopalFaceRank P = n → restrictComplex (L P) R = restrictComplex B P) :
    ∀ P ∈ C, polytopalFaceRank P < n + 1 →
      restrictComplex (rankExtendFamily n K L P) R = restrictComplex B P := by
  intro P hPC hPr
  by_cases hP : polytopalFaceRank P < n
  · rw [rankExtendFamily_old n K L hP]
    exact hold P hPC hP
  · have he : polytopalFaceRank P = n := by omega
    rw [rankExtendFamily_new n K L he]
    exact hnew P hPC he

end
end RitzMain.Geometry.Collar
