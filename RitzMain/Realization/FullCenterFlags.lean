import RitzMain.Realization.PolytopalCenterFlagTriangulation

/-! A full actual simplex determines an ordered flag in the ambient ranks. -/

set_option autoImplicit false
open Set
open scoped Classical
noncomputable section

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A full simplex has exactly one flag face at each dimension. The order is
recovered from the actual affine dimensions of its nested polytope faces. -/
theorem HasCellCenterFlag.exists_strictMono_full {d : ℕ} (hd : Module.finrank ℝ E = d)
    {C : Set (Set E)} {c : Set E → E} {P : Set E} {s : Finset E}
    (h : HasCellCenterFlag C c P s) (hcard : s.card = d + 1)
    (hne : ∀ Q ∈ C, Q.Nonempty)
    (hinter : ∀ Q ∈ C, ∀ F ∈ C, IsExposed ℝ Q (Q ∩ F) ∧ IsExposed ℝ F (Q ∩ F)) :
    ∃ G : Fin (d + 1) → Set E, StrictMono G ∧
      (∀ j, G j ∈ C ∧ G j ⊆ P ∧ polytopalFaceRank (G j) = j.val) ∧
      range (fun j => c (G j)) = (s : Set E) := by
  obtain ⟨A, _hA, hAC, hChain, hImage⟩ := h
  have hRankLt {Q F : Set E} (hQ : Q ∈ A) (hF : F ∈ A) (hQF : Q ⊂ F) :
      polytopalFaceRank Q < polytopalFaceRank F := by
    have hQe := (hinter F (hAC F hF).1 Q (hAC Q hQ).1).1
    rw [inter_eq_right.mpr hQF.le] at hQe
    exact polytopalFaceRank_lt_of_proper_exposed hQe (hne Q (hAC Q hQ).1) hQF.ne
  have hInj : Set.InjOn (polytopalFaceRank (E := E)) (A : Set (Set E)) := by
    intro Q hQ F hF hEq
    by_contra hNe
    rcases hChain Q hQ F hF hNe with hlt | hlt
    · exact (hRankLt hQ hF hlt).ne hEq
    · exact (hRankLt hF hQ hlt).ne hEq.symm
  have hRankBound (Q : Set E) : polytopalFaceRank Q ≤ d := hd ▸ polytopalFaceRank_le_ambient Q
  have hRanksSub : A.image polytopalFaceRank ⊆ Finset.range (d + 1) := by
    intro j hj
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hRankBound Q))
  have hAcard : d + 1 ≤ A.card := by
    rw [← hcard, ← hImage]
    exact Finset.card_image_le
  have hRanks : A.image polytopalFaceRank = Finset.range (d + 1) := by
    apply Finset.eq_of_subset_of_card_le hRanksSub
    rw [Finset.card_range, Finset.card_image_of_injOn hInj]
    exact hAcard
  have hFind (j : Fin (d + 1)) : ∃ Q ∈ A, polytopalFaceRank Q = j.val := by
    apply Finset.mem_image.mp
    rw [hRanks]
    exact Finset.mem_range.mpr j.isLt
  choose G hGmem hGrank using hFind
  have hStrict : StrictMono G := by
    intro i j hij
    have hne' : G i ≠ G j := by
      intro hEq
      have h := congrArg polytopalFaceRank hEq
      rw [hGrank, hGrank] at h
      exact (Nat.ne_of_lt (show i.val < j.val from hij)) h
    rcases hChain (G i) (hGmem i) (G j) (hGmem j) hne' with hlt | hlt
    · exact hlt
    · have h := hRankLt (hGmem j) (hGmem i) hlt
      rw [hGrank, hGrank] at h
      exact False.elim ((Nat.not_lt_of_ge (show i.val ≤ j.val from hij.le)) h)
  refine ⟨G, hStrict, fun j => ⟨(hAC _ (hGmem j)).1, (hAC _ (hGmem j)).2, hGrank j⟩, ?_⟩
  rw [← hImage, Finset.coe_image]
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨G j, hGmem j, rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    let j : Fin (d + 1) := ⟨polytopalFaceRank Q, Nat.lt_succ_of_le (hRankBound Q)⟩
    have hG : G j = Q := hInj (hGmem j) hQ (hGrank j)
    exact ⟨j, congrArg c hG⟩

end RitzMain.Geometry.SmoothCut
