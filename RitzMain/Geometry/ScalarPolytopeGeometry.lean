import RitzMain.Geometry.SupportingFaceCover
import Mathlib.Analysis.Normed.Group.Bounded

/-!
Actual scalar images of finite polytopes, supporting faces and seed fits.

Only scalar multiplication is used. Exposed faces are transported by an
explicit inverse-scaled continuous functional. A positive seed fit is chosen
from an actual outer interior ball and an actual positive norm bound of the
bounded seed, with no supplied fit or shape oracle and no energy claim.
-/

set_option autoImplicit false
open Set Metric
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scaledPolytopeVertices (r : ℝ) (V : Finset E) : Finset E := by
  classical
  exact V.image (fun x => r • x)

theorem coe_scaledPolytopeVertices (r : ℝ) (V : Finset E) :
    (scaledPolytopeVertices r V : Set E) = r • (V : Set E) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩

theorem convexHull_scaledPolytopeVertices (r : ℝ) (V : Finset E) :
    convexHull ℝ (scaledPolytopeVertices r V : Set E) = r • convexHull ℝ (V : Set E) := by
  rw [coe_scaledPolytopeVertices]
  exact convexHull_smul r (V : Set E)

theorem zero_mem_interior_smul_set {P : Set E} (h0 : (0 : E) ∈ interior P)
    (r : ℝ) (hr : r ≠ 0) : (0 : E) ∈ interior (r • P) := by
  rw [interior_smul₀ hr]
  exact ⟨0, h0, smul_zero r⟩

theorem frontier_smul_set (P : Set E) (r : ℝ) (hr : r ≠ 0) :
    frontier (r • P) = r • frontier P :=
  ((Homeomorph.smulOfNeZero r hr).image_frontier P).symm

theorem zero_mem_interior_scaledPolytopeHull (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (r : ℝ) (hr : r ≠ 0) :
    (0 : E) ∈ interior (convexHull ℝ (scaledPolytopeVertices r V : Set E)) := by
  rw [convexHull_scaledPolytopeVertices]
  exact zero_mem_interior_smul_set h0 r hr

theorem frontier_scaledPolytopeHull (V : Finset E) (r : ℝ) (hr : r ≠ 0) :
    frontier (convexHull ℝ (scaledPolytopeVertices r V : Set E)) =
      r • frontier (convexHull ℝ (V : Set E)) := by
  rw [convexHull_scaledPolytopeVertices]
  exact frontier_smul_set _ r hr

/-- The exposing functional is explicitly r inverse times the original
one, so maximizer comparisons are preserved even for a negative scalar. -/
theorem isExposed_smul_set {P G : Set E} (hG : IsExposed ℝ P G)
    (r : ℝ) (hr : r ≠ 0) : IsExposed ℝ (r • P) (r • G) := by
  rintro ⟨_x, z, hzG, rfl⟩
  obtain ⟨l, hl⟩ := hG ⟨z, hzG⟩
  let L : E →L[ℝ] ℝ := r⁻¹ • l
  have hformula (y : E) : L (r • y) = l y := by
    change r⁻¹ * l (r • y) = l y
    rw [map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  refine ⟨L, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hyG, rfl⟩
    have hy : y ∈ P ∧ ∀ w ∈ P, l w ≤ l y := by simpa only [hl, mem_setOf_eq] using hyG
    refine ⟨⟨y, hy.1, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [hformula w, hformula y]
    exact hy.2 w hw
  · rintro ⟨⟨y, hyP, rfl⟩, hymax⟩
    refine ⟨y, ?_, rfl⟩
    rw [hl]
    refine ⟨hyP, fun w hw => ?_⟩
    have hle := hymax (r • w) ⟨w, hw, rfl⟩
    rw [hformula w, hformula y] at hle
    exact hle

theorem smul_mem_properSupportingFaces {P G : Set E}
    (hG : G ∈ properSupportingFaces P) (r : ℝ) (hr : r ≠ 0) :
    r • G ∈ properSupportingFaces (r • P) := by
  refine ⟨hG.1.image (fun x => r • x), ?_, isExposed_smul_set hG.2.2 r hr⟩
  intro heq
  apply hG.2.1
  have h := congrArg (fun S : Set E => r⁻¹ • S) heq
  simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using h

theorem exists_unscaled_properSupportingFace {P G : Set E} (r : ℝ) (hr : r ≠ 0)
    (hG : G ∈ properSupportingFaces (r • P)) :
    ∃ H ∈ properSupportingFaces P, r • H = G := by
  refine ⟨r⁻¹ • G, ?_, ?_⟩
  · have h := smul_mem_properSupportingFaces hG r⁻¹ (inv_ne_zero hr)
    simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using h
  · rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

theorem positive_scalar_dist (r : ℝ) (hr : 0 < r) (x y : E) :
    dist (r • x) (r • y) = r * dist x y := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm]

/-- An actual outer interior ball and actual bounded-seed norm bound choose
rho=epsilon/(4R). Twice the scaled seed then lies in the half outer interior. -/
theorem exists_positive_scalar_fit_bounded {P Q : Set E} (hbounded : Bornology.IsBounded P)
    (h0Q : (0 : E) ∈ interior Q) :
    ∃ ρ : ℝ, 0 < ρ ∧ (2 : ℝ) • (ρ • P) ⊆ interior ((1 / 2 : ℝ) • Q) := by
  have hhalf0 : (0 : E) ∈ interior ((1 / 2 : ℝ) • Q) :=
    zero_mem_interior_smul_set h0Q _ (by norm_num)
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp isOpen_interior) (0 : E) hhalf0
  obtain ⟨R, hR, hbound⟩ := hbounded.exists_pos_norm_le
  let ρ : ℝ := ε / (4 * R)
  have hρ : 0 < ρ := div_pos hε (mul_pos (by norm_num) hR)
  have halg : (2 : ℝ) * ρ * R = ε / 2 := by
    dsimp only [ρ]
    field_simp [hR.ne']
    ring
  refine ⟨ρ, hρ, ?_⟩
  rintro _ ⟨_y, ⟨z, hzP, rfl⟩, rfl⟩
  apply hball
  have hnorm : ‖(2 : ℝ) • (ρ • z)‖ < ε := by
    calc
      _ = ((2 : ℝ) * ρ) * ‖z‖ := by
        rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) hρ)]
      _ ≤ (2 : ℝ) * ρ * R := mul_le_mul_of_nonneg_left (hbound z hzP)
        (mul_pos (by norm_num) hρ).le
      _ = ε / 2 := halg
      _ < ε := by linarith
  simpa only [mem_ball, dist_zero_right] using hnorm

theorem exists_positive_scalar_fit_finite_hulls (Vp Vq : Finset E)
    (h0q : (0 : E) ∈ interior (convexHull ℝ (Vq : Set E))) :
    ∃ ρ : ℝ, 0 < ρ ∧ (2 : ℝ) • (ρ • convexHull ℝ (Vp : Set E)) ⊆
      interior ((1 / 2 : ℝ) • convexHull ℝ (Vq : Set E)) :=
  exists_positive_scalar_fit_bounded (Vp.finite_toSet.isCompact_convexHull ℝ).isBounded h0q

/-- The fitted seed is the hull of actual uniformly scaled finite vertices,
keeps zero as an interior point, and satisfies the strict Source B4.2 nesting.
All choices depend only on the two given fixed bodies, before grading data. -/
theorem exists_actual_scaled_seed_fit (Vp Vq : Finset E)
    (h0p : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (h0q : (0 : E) ∈ interior (convexHull ℝ (Vq : Set E))) :
    ∃ ρ : ℝ, 0 < ρ ∧
      convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E) = ρ • convexHull ℝ (Vp : Set E) ∧
      (0 : E) ∈ interior (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)) ∧
      (2 : ℝ) • convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E) ⊆
        interior ((1 / 2 : ℝ) • convexHull ℝ (Vq : Set E)) := by
  obtain ⟨ρ, hρ, hfit⟩ := exists_positive_scalar_fit_finite_hulls Vp Vq h0q
  refine ⟨ρ, hρ, convexHull_scaledPolytopeVertices ρ Vp,
    zero_mem_interior_scaledPolytopeHull Vp h0p ρ hρ.ne', ?_⟩
  rw [convexHull_scaledPolytopeVertices]
  exact hfit

end
end RitzMain.Geometry.Collar
