import RitzMain.Realization.SmoothVertexSeparation

/-! The sign patch outside the inner collar preserves the true side. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Geometry.C2LevelRayData
open Set Metric

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {Ω : Set X} {hC2 : HasOneSidedC2Boundary Ω}

theorem exists_patchedVertexHeight_side_away (D : C2LevelRayData Ω hC2)
    (hΩ : IsOpen Ω) (hΓ : IsCompact (frontier Ω)) (hΓne : (frontier Ω).Nonempty) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (A H : ℝ), 0 ≤ A → A * H ^ 2 < ε → ∀ x : X,
        D.innerRadius / 4 ≤ infDist x (frontier Ω) →
        (D.patchedVertexHeight A H x < 0 ↔ x ∈ Ω) ∧
        (0 < D.patchedVertexHeight A H x ↔ x ∉ closure Ω) := by
  classical
  let P := thickening (3 * D.innerRadius / 4) (frontier Ω)
  let S := closure P ∩ {x : X | D.innerRadius / 4 ≤ infDist x (frontier Ω)}
  have hClosed : IsClosed {x : X | D.innerRadius / 4 ≤ infDist x (frontier Ω)} :=
    isClosed_le continuous_const (continuous_infDist_pt _)
  have hPbound : Bornology.IsBounded P := hΓ.isBounded.thickening
  have hS : IsCompact S := hPbound.isCompact_closure.inter_right hClosed
  have hWide (x : X) (hx : x ∈ closure P) : x ∈ thickening D.outerRadius (frontier Ω) := by
    have h : closure P ⊆ {x : X | infDist x (frontier Ω) ≤ 3 * D.innerRadius / 4} :=
      closure_minimal (fun y hy => ((mem_thickening_iff_infDist_lt hΓne).mp hy).le)
        (isClosed_le (continuous_infDist_pt _) continuous_const)
    apply (mem_thickening_iff_infDist_lt hΓne).mpr
    have hh : infDist x (frontier Ω) ≤ 3 * D.innerRadius / 4 := h hx
    linarith [D.inner_le_outer_half, D.outer_pos]
  have hNotFront (x : X) (hx : D.innerRadius / 4 ≤ infDist x (frontier Ω)) :
      x ∉ frontier Ω := by
    intro hf
    rw [infDist_zero_of_mem hf] at hx
    linarith [D.inner_pos]
  obtain ⟨ε, hε, hMin⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ε ≤ |D.ρ x| := by
    by_cases hNE : S.Nonempty
    · obtain ⟨x, hx, hmin⟩ :=
        hS.exists_isMinOn hNE (D.ρ_smooth.continuous.abs.continuousOn)
      have hNF := hNotFront x hx.2
      have hnonzero : D.ρ x ≠ 0 := fun hz => hNF ((D.signs x (hWide x hx.1)).2.1.mp hz)
      exact ⟨|D.ρ x|, abs_pos.mpr hnonzero, hmin⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hNE ⟨x, hx⟩).elim⟩
  refine ⟨ε, hε, ?_⟩
  intro A H hA hShift x hx
  have hnF := hNotFront x hx
  have hcl : x ∈ closure Ω ↔ x ∈ Ω := by
    refine ⟨?_, fun h => subset_closure h⟩
    intro hc
    by_contra hne
    exact hnF ⟨hc, fun hi => hne (interior_subset hi)⟩
  unfold patchedVertexHeight
  split_ifs with hP hxΩ
  · have hs : x ∈ S := ⟨subset_closure hP, hx⟩
    have hρ := D.signs x (hWide x hs.1)
    have hAbs := hMin x hs
    have hShift₀ : 0 ≤ A * H ^ 2 := mul_nonneg hA (sq_nonneg _)
    constructor
    · refine ⟨fun h => hρ.1.mp (by linarith), fun hm => ?_⟩
      have hNeg := hρ.1.mpr hm
      rw [abs_of_neg hNeg] at hAbs
      linarith
    · refine ⟨?_, fun h => add_pos_of_pos_of_nonneg (hρ.2.2.mpr h) hShift₀⟩
      intro hp hc
      have hNeg := hρ.1.mpr (hcl.mp hc)
      rw [abs_of_neg hNeg] at hAbs
      linarith
  · simp [hxΩ, subset_closure hxΩ]
  · simp [hxΩ, hcl]

end RitzMain.Geometry.C2LevelRayData
