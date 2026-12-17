import RitzMain.Realization.C2ScaledLevelCorrection
import RitzMain.Geometry.NearIdentity

/-! Exact level signs on the smaller collar follow from the actual ambient
homeomorphism and its inverse displacement bound. -/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry

def levelTimeOne : IsotopyTime := ⟨1, zero_le_one, le_rfl⟩

@[simp] theorem levelTimeOne_val : (levelTimeOne : ℝ) = 1 := rfl

namespace C2LevelRayData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {Ω : Set E} {hC2 : HasOneSidedC2Boundary Ω}

theorem ambient_level_signs (D : C2LevelRayData Ω hC2) (ε : E → ℝ) (q : ℝ)
    {e : E → E} {k : ℝ≥0} (he : LipschitzWith k e) (hk : k < 1)
    {b : ℝ} (hb : b < D.innerRadius / 2) (hNorm : ∀ x, ‖e x‖ ≤ b)
    (hMatch : ∀ x ∈ D.innerSet, D.ρ (x + e x) + ε (x + e x) + q = D.ρ x) :
    let F := ambientHomeomorph he hk levelTimeOne
    ∀ y ∈ thickening (D.innerRadius / 2) (frontier Ω),
      (y ∈ F '' Ω ↔ D.ρ y + ε y < -q) ∧
      (y ∈ frontier (F '' Ω) ↔ D.ρ y + ε y = -q) ∧
      (y ∉ closure (F '' Ω) ↔ -q < D.ρ y + ε y) := by
  intro F y hy
  let x := F.symm y
  have hFx : F x = y := F.apply_symm_apply y
  have hInv : dist x y ≤ b := by
    simpa only [x, F, dist_eq_norm] using inverse_displacement he hk hNorm levelTimeOne y
  have hx : x ∈ D.innerSet := by
    obtain ⟨z, hz, hdist⟩ := mem_thickening_iff.mp hy
    exact mem_thickening_iff.mpr ⟨z, hz, by linarith [dist_triangle x y z]⟩
  have hImg (S : Set E) : y ∈ F '' S ↔ x ∈ S := by
    constructor
    · rintro ⟨w, hw, heq⟩
      exact F.injective (heq.trans hFx.symm) ▸ hw
    · intro hxS
      exact ⟨x, hxS, hFx⟩
  have hFr : y ∈ frontier (F '' Ω) ↔ x ∈ frontier Ω := by
    rw [← F.image_frontier, hImg]
  have hCl : y ∈ closure (F '' Ω) ↔ x ∈ closure Ω := by
    rw [← F.image_closure, hImg]
  have hxVal : x + e x = y := by simpa only [F, ambientHomeomorph_apply, levelTimeOne_val, one_smul] using hFx
  have hVal := hMatch x hx
  rw [hxVal] at hVal
  obtain ⟨hN, hZ, hP⟩ := D.signs x (D.innerSet_subset_outerSet hx)
  have hNeg : D.ρ y + ε y < -q ↔ D.ρ x < 0 := by
    rw [← hVal]
    constructor <;> intro h <;> linarith
  have hZero : D.ρ y + ε y = -q ↔ D.ρ x = 0 := by
    rw [← hVal]
    constructor <;> intro h <;> linarith
  have hPos : -q < D.ρ y + ε y ↔ 0 < D.ρ x := by
    rw [← hVal]
    constructor <;> intro h <;> linarith
  exact ⟨(hImg Ω).trans (hN.symm.trans hNeg.symm),
    hFr.trans (hZ.symm.trans hZero.symm), (not_congr hCl).trans (hP.symm.trans hPos.symm)⟩

end C2LevelRayData
end RitzMain.Geometry
