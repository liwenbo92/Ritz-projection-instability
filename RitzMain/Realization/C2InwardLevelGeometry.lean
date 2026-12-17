import RitzMain.Realization.C2AmbientPatchedLevel
import RitzMain.Geometry.SmallCompactError
import RitzMain.Realization.UniformPerturbedBoundaryCharts

/-! The actual approximate level-set geometry follows from the scaled collar
correction, compact error extension and the existing ambient isotopy. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry
namespace C2LevelRayData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {Ω : Set E} {hC2 : HasOneSidedC2Boundary Ω}

/-- The collar level set has an actual inward ambient homeomorphism
certificate at the fixed threshold. The error hypotheses concern the
approximate scalar field on the fixed outer collar. -/
theorem exists_inward_level_geometry (D : C2LevelRayData Ω hC2)
    (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (A B L : ℝ≥0) (hAB : B < A) :
    ∃ (M J H₀ : ℝ≥0) (R : ℝ) (Mchart : ℝ≥0), 0 < H₀ ∧ 0 < R ∧
      ∀ H : ℝ≥0, 0 < H → H ≤ H₀ → ∀ ε : E → ℝ,
        LipschitzOnWith (L * H) ε D.outerSet →
        (∀ x ∈ D.outerSet, |ε x| ≤ (↑(B * H ^ 2) : ℝ)) →
        ∃ (e : E → E) (k : ℝ≥0) (he : LipschitzWith k e) (hk : k < 1),
          let F := ambientHomeomorph he hk
          let U := F levelTimeOne '' Ω
          let b := (↑(M * H ^ 2) : ℝ)
          HasCompactSupport e ∧ (∀ x, ‖e x‖ ≤ b) ∧ k ≤ J * H ∧
          (∀ θ : IsotopyTime, 0 < (θ : ℝ) → closure (F θ '' Ω) ⊆ Ω) ∧
          IsCompact (closure U) ∧
          hausdorffEDist (closure U) (closure Ω) ≤ ENNReal.ofReal b ∧
          hausdorffEDist (frontier U) (frontier Ω) ≤ ENNReal.ofReal b ∧
          {x | x ∈ Ω ∧ b < infDist x (frontier Ω)} ⊆ U ∧
          (U = (Ω \ thickening (D.innerRadius / 2) (frontier Ω)) ∪
            {y | y ∈ thickening (D.innerRadius / 2) (frontier Ω) ∧
              D.ρ y + ε y < -(↑(A * H ^ 2) : ℝ)}) ∧
          (∀ y ∈ thickening (D.innerRadius / 2) (frontier Ω),
            (y ∈ U ↔ D.ρ y + ε y < -(↑(A * H ^ 2) : ℝ)) ∧
            (y ∈ frontier U ↔ D.ρ y + ε y = -(↑(A * H ^ 2) : ℝ)) ∧
            (y ∉ closure U ↔ -(↑(A * H ^ 2) : ℝ) < D.ρ y + ε y)) ∧
          ∀ θ : IsotopyTime, ∀ y ∈ frontier (F θ '' Ω),
            ∃ G : BoundaryGraph (F θ '' Ω) y, G.radius = R ∧ LipschitzWith Mchart G.height := by
  have hFcompact : IsCompact (frontier Ω) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨R, Mchart, κ, hR, hκ, _, hChart⟩ :=
    hC2.exists_uniform_ambientHomeomorph_boundaryCharts hΩ hcompact
  obtain ⟨P, Q, H₁, hH₁, hCorrection⟩ := D.exists_scaled_level_correction A B L hAB
  obtain ⟨C, _, hExt⟩ := exists_small_compact_error_extension (E := E)
  obtain ⟨_, _, hExtD⟩ := hExt D.innerSet hFcompact.isBounded.thickening
  obtain ⟨H₂, hH₂, hExtension⟩ := hExtD Q P
  let M := C * P
  let J := C * (Q + P)
  let H₃ := κ / (J + 1)
  let H₄ := Real.toNNReal (D.innerRadius / (4 * ((M : ℝ) + 1)))
  let H₀ := min 1 (min H₁ (min H₂ (min H₃ H₄)))
  have hr := D.inner_pos
  have hH₃ : 0 < H₃ := div_pos hκ (by positivity)
  have hH₄c : (H₄ : ℝ) = D.innerRadius / (4 * ((M : ℝ) + 1)) :=
    Real.coe_toNNReal _ (by positivity)
  have hH₄ : 0 < H₄ := by
    change (0 : ℝ) < (H₄ : ℝ)
    rw [hH₄c]
    positivity
  have hH₀ : 0 < H₀ := lt_min zero_lt_one (lt_min hH₁ (lt_min hH₂ (lt_min hH₃ hH₄)))
  refine ⟨M, J, H₀, R, Mchart, hH₀, hR, ?_⟩
  intro H hH hBound ε hε hB
  have hOne : H ≤ 1 := hBound.trans (min_le_left _ _)
  have hTail : H ≤ min H₁ (min H₂ (min H₃ H₄)) := hBound.trans (min_le_right _ _)
  have hTail' : H ≤ min H₂ (min H₃ H₄) := hTail.trans (min_le_right _ _)
  have hTail'' : H ≤ min H₃ H₄ := hTail'.trans (min_le_right _ _)
  obtain ⟨g, hgLip, hgBound, hgMatch, hgIn⟩ :=
    hCorrection H hH (hTail.trans (min_le_left _ _)) ε hε hB
  obtain ⟨e, k, hEq, hNorm, he, hkJ, hkhalf, hSupp, _⟩ :=
    hExtension H (hTail'.trans (min_le_left _ _)) g hgLip hgBound
  have hk : k < 1 := hkhalf.trans (by norm_num)
  have hkκ : k ≤ κ := by
    have hH₃le : H ≤ H₃ := hTail''.trans (min_le_left _ _)
    have hH₃mul : H * (J + 1) ≤ κ := (le_div_iff₀ (by positivity : 0 < J + 1)).mp hH₃le
    calc
      k ≤ J * H := hkJ
      _ = H * J := mul_comm _ _
      _ ≤ H * (J + 1) := mul_le_mul_right (le_self_add) H
      _ ≤ κ := hH₃mul
  have hMargin : (↑(M * H ^ 2) : ℝ) < D.innerRadius / 2 := by
    have hH₄le : (H : ℝ) ≤ D.innerRadius / (4 * ((M : ℝ) + 1)) := by
      rw [← hH₄c]
      exact hTail''.trans (min_le_right _ _)
    have hMul := (le_div_iff₀ (by positivity : 0 < 4 * ((M : ℝ) + 1))).mp hH₄le
    have hHSq : H ^ 2 ≤ H := by
      simpa only [pow_two, mul_one] using mul_le_mul_right hOne H
    have hHSq' : (H : ℝ) ^ 2 ≤ (H : ℝ) := by exact_mod_cast hHSq
    have hScale : (M : ℝ) * (H : ℝ) ^ 2 ≤ (M : ℝ) * (H : ℝ) :=
      mul_le_mul_of_nonneg_left hHSq' M.coe_nonneg
    simp only [NNReal.coe_mul, NNReal.coe_pow]
    nlinarith [H.coe_nonneg]
  have hMatch (x : E) (hx : x ∈ D.innerSet) :
      D.ρ (x + e x) + ε (x + e x) + (↑(A * H ^ 2) : ℝ) = D.ρ x := by
    rw [hEq hx]
    exact (hgMatch x hx).2
  let F := ambientHomeomorph he hk
  have hIn (θ : IsotopyTime) (hθ : 0 < (θ : ℝ)) : F θ '' frontier Ω ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    change ambientHomeomorph he hk θ x ∈ Ω
    rw [ambientHomeomorph_apply, hEq (D.frontier_subset_innerSet hx)]
    exact hgIn x hx θ hθ θ.property.2
  have hClosed (θ : IsotopyTime) (hθ : 0 < (θ : ℝ)) : closure (F θ '' Ω) ⊆ Ω :=
    closure_image_subset_of_boundary_inward he hk hNorm hΩ (hC2.regular_open hΩ) hIn θ hθ
  have hEndInside : F levelTimeOne '' Ω ⊆ Ω :=
    subset_closure.trans (hClosed levelTimeOne (by simp))
  refine ⟨e, k, he, hk, hSupp, hNorm, hkJ, hClosed, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCompact_closure_image he hk levelTimeOne hcompact
  · change hausdorffEDist (closure (F levelTimeOne '' Ω)) (closure Ω) ≤ _
    rw [← (F levelTimeOne).image_closure]
    exact hausdorffEDist_image_le he hk hNorm levelTimeOne _
  · change hausdorffEDist (frontier (F levelTimeOne '' Ω)) (frontier Ω) ≤ _
    rw [← (F levelTimeOne).image_frontier]
    exact hausdorffEDist_image_le he hk hNorm levelTimeOne _
  · exact deep_interior_subset_image he hk hNorm levelTimeOne Ω
  · exact D.ambient_eq_inward_level_patch ε _ he hk hMargin hNorm hMatch hEndInside
  · exact D.ambient_level_signs ε _ he hk hMargin hNorm hMatch
  · intro θ y hy
    obtain ⟨G, hRad, hLip, _⟩ := hChart he hk hkκ θ y hy
    exact ⟨G, hRad, hLip⟩

end C2LevelRayData
end RitzMain.Geometry
