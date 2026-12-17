import RitzMain.Analysis.BarycentricStiffness
import RitzMain.Geometry.FirstOrderRemainder

/-!
# Quadratic curvature after a small affine change of variables

The fixed reference basis supplies one interior ball. Oscillation on
that simplex bounds the full linear part of any affine map to Z, with
one power of the scale. The second power follows by applying the chain
rule to an outer function whose derivative is Lipschitz on the image.
No derivative estimates along segments outside the image are required.

-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Prism
open RitzMain.Analysis.Sobolev Set Metric
open scoped NNReal

variable {d : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem affine_linear_norm_of_oscillation (T : E d →ᵃ[ℝ] Z)
    {S : Set (E d)} {z : E d} {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hball : closedBall z r ⊆ S)
    (hosc : ∀ x ∈ S, ∀ y ∈ S, dist (T x) (T y) ≤ D) :
    ‖T.linear.toContinuousLinearMap‖ ≤ D/r := by
  let L := T.linear.toContinuousLinearMap
  apply L.opNorm_le_bound (div_nonneg hD hr.le)
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have hwpos := norm_pos_iff.mpr hw
  let a := r / ‖w‖
  have ha : 0 < a := div_pos hr hwpos
  let y := z + a • w
  have hyz : y - z = a • w := by simp [y]
  have hy : y ∈ closedBall z r := by
    rw [mem_closedBall, dist_eq_norm, hyz, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (div_mul_cancel₀ r hwpos.ne').le
  have he : L (a • w) = T y - T z := by
    rw [← hyz]
    exact T.linearMap_vsub y z
  have hnorm : a * ‖L w‖ ≤ D := by
    calc
      _ = ‖L (a • w)‖ := by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      _ = dist (T y) (T z) := by rw [he, dist_eq_norm]
      _ ≤ D := hosc y (hball hy) z (hball (mem_closedBall_self hr.le))
  change ‖L w‖ ≤ D/r * ‖w‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  have h := (div_le_iff₀ hwpos).mp (show r * ‖L w‖ / ‖w‖ ≤ D by
    simpa only [a, div_mul_eq_mul_div] using hnorm)
  simpa only [mul_comm r] using h

/-- The curvature constant precedes H, the affine map, the target box
and the outer function. The last Lipschitz constant may depend on all
these data. The bound on the derivative alone cannot control an
arbitrarily large additive linear part of G. -/
theorem small_affine_chart [FiniteDimensional ℝ Z]
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (A K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (H : ℝ≥0) (T : E d →ᵃ[ℝ] Z) (G : Z → E d) (box : Set Z),
      MapsTo T (convexHull ℝ (range b)) box →
      (∀ x ∈ convexHull ℝ (range b), ∀ y ∈ convexHull ℝ (range b),
        dist (T x) (T y) ≤ (A : ℝ) * (H : ℝ)) →
      (∀ w ∈ box, ContDiffAt ℝ 2 G w) → LipschitzOnWith K (fderiv ℝ G) box →
      (∀ x ∈ convexHull ℝ (range b), ContDiffAt ℝ 2 (G ∘ T) x) ∧
      LipschitzOnWith (C * H^2) (fderiv ℝ (G ∘ T)) (convexHull ℝ (range b)) ∧
      ∃ B : ℝ≥0, LipschitzOnWith B (G ∘ T) (convexHull ℝ (range b)) := by
  obtain ⟨z, hz⟩ := affineBasisHull_interior_nonempty b
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hz)
  let M : ℝ≥0 := ⟨(A : ℝ)/r, div_nonneg A.coe_nonneg hr.le⟩
  refine ⟨K * M^2, ?_⟩
  intro H T G box hmap hosc hG hK
  let L := T.linear.toContinuousLinearMap
  have hL : ‖L‖ ≤ (M : ℝ) * (H : ℝ) := by
    change ‖T.linear.toContinuousLinearMap‖ ≤ (A : ℝ)/r * (H : ℝ)
    rw [div_mul_eq_mul_div]
    exact affine_linear_norm_of_oscillation T hr (by positivity) hball hosc
  have hdecomp : (T : E d → Z) = fun x => L x + T 0 := T.decomp
  have hT : ContDiff ℝ 2 (T : E d → Z) := by
    rw [hdecomp]
    exact L.contDiff.add contDiff_const
  have hdT (x : E d) : HasFDerivAt T L x := by
    rw [hdecomp]
    exact L.hasFDerivAt.add_const (T 0)
  have hc (x : E d) (hx : x ∈ convexHull ℝ (range b)) : ContDiffAt ℝ 2 (G ∘ T) x :=
    (hG _ (hmap hx)).comp x hT.contDiffAt
  have hchain (x : E d) (hx : x ∈ convexHull ℝ (range b)) :
      fderiv ℝ (G ∘ T) x = (fderiv ℝ G (T x)).comp L := by
    have hg : DifferentiableAt ℝ G (T x) := (hG _ (hmap hx)).differentiableAt (by norm_num)
    exact (hg.hasFDerivAt.comp x (hdT x)).fderiv
  refine ⟨hc, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hxy : dist (T x) (T y) ≤ (M : ℝ) * (H : ℝ) * dist x y := by
      have he : L (x-y) = T x - T y := T.linearMap_vsub x y
      rw [dist_eq_norm, dist_eq_norm, ← he]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    let D := fderiv ℝ G (T x) - fderiv ℝ G (T y)
    have hd : ‖D‖ ≤ (K : ℝ) * ((M : ℝ) * (H : ℝ) * dist x y) := by
      have h := hK.dist_le_mul (T x) (hmap hx) (T y) (hmap hy)
      rw [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)
    have he : fderiv ℝ (G ∘ T) x - fderiv ℝ (G ∘ T) y = D.comp L := by
      rw [hchain x hx, hchain y hy]
      ext w <;> rfl
    rw [dist_eq_norm, he]
    calc
      ‖D.comp L‖ ≤ ‖D‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((K : ℝ) * ((M : ℝ) * (H : ℝ) * dist x y)) * ((M : ℝ) * (H : ℝ)) :=
        mul_le_mul hd hL (norm_nonneg L) ((norm_nonneg D).trans hd)
      _ = (↑(K * M^2 * H^2) : ℝ) * dist x y := by
        simp only [NNReal.coe_mul, NNReal.coe_pow]
        ring
  · have h1 : ContDiffOn ℝ 1 (G ∘ T) (convexHull ℝ (range b)) := by
      intro x hx
      have h1x : ContDiffAt ℝ 1 (G ∘ T) x := (hc x hx).of_le (by norm_num)
      exact h1x.contDiffWithinAt
    exact h1.exists_lipschitzOnWith one_ne_zero (convex_convexHull ℝ _) (affineBasisHull_isCompact b)

end RitzPk.Completion.Geometry.Prism
