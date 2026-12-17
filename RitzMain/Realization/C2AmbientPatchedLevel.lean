import RitzMain.Realization.C2AmbientLevelMatch

/-! The whole domain is the unchanged part outside the smaller collar
together with the literal threshold sublevel inside it. -/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry
namespace C2LevelRayData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {Ω : Set E} {hC2 : HasOneSidedC2Boundary Ω}

theorem ambient_eq_inward_level_patch (D : C2LevelRayData Ω hC2) (ε : E → ℝ) (q : ℝ)
    {e : E → E} {k : ℝ≥0} (he : LipschitzWith k e) (hk : k < 1)
    {b : ℝ} (hb : b < D.innerRadius / 2) (hNorm : ∀ x, ‖e x‖ ≤ b)
    (hMatch : ∀ x ∈ D.innerSet, D.ρ (x + e x) + ε (x + e x) + q = D.ρ x)
    (hInner : ambientHomeomorph he hk levelTimeOne '' Ω ⊆ Ω) :
    let V := thickening (D.innerRadius / 2) (frontier Ω)
    ambientHomeomorph he hk levelTimeOne '' Ω =
      (Ω \ V) ∪ {y | y ∈ V ∧ D.ρ y + ε y < -q} := by
  intro V
  let F := ambientHomeomorph he hk levelTimeOne
  let U := F '' Ω
  have hSign := D.ambient_level_signs ε q he hk hb hNorm hMatch
  change U = (Ω \ V) ∪ {y | y ∈ V ∧ D.ρ y + ε y < -q}
  ext y
  by_cases hy : y ∈ V
  · simp [hy]
    exact (hSign y hy).1
  · have hOut : y ∈ U ↔ y ∈ Ω := by
      refine ⟨fun h => hInner h, fun h => ?_⟩
      by_cases hAll : Ω = univ
      · simp [U, hAll]
      obtain ⟨z, hz, _⟩ := exists_mem_frontier_infDist_compl_eq_dist h hAll
      have hDist : D.innerRadius / 2 ≤ infDist y (frontier Ω) := by
        apply le_of_not_gt
        intro hd
        exact hy ((mem_thickening_iff_infDist_lt ⟨z, hz⟩).mpr hd)
      exact deep_interior_subset_image he hk hNorm levelTimeOne Ω ⟨h, hb.trans_le hDist⟩
    simp [hy, hOut]

end C2LevelRayData
end RitzMain.Geometry
