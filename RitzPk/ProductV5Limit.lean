import RitzPk.ProductV5Sum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

open RitzMain.Geometry AffineInterpolation CornerV5 LocalEnergy Completion Polygon
namespace Assembly
variable {ι : Type} (P : Polygon Ω ι) (M : BoundaryFittedMesh Ω)
variable (hΩ : Bornology.IsBounded (Ω : Set V)) {κ : ℝ}
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)
local notation "μ" => volume.restrict (Ω : Set V)
local notation "Aff" => V →ᵃ[ℝ] ℝ

theorem residual_lip (u v : H01 Ω) :
    ‖H01_gradient Ω (u-R u) - H01_gradient Ω (v-R v)‖ ≤
      ‖H01_gradient Ω u - H01_gradient Ω v‖ := by
  let w : F := ⟨R u - R v,(simplicialFullPk Ω 1 M.complex).sub_mem
    (meshRitz_variational (by decide) Ω hΩ 1 M u).1
    (meshRitz_variational (by decide) Ω hΩ 1 M v).1⟩
  have he : inner ℝ (H01_gradient Ω (u-R u) - H01_gradient Ω (v-R v))
      (H01_gradient Ω w.val) = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr ((CornerV5.orthogonal (by decide) hΩ M u w).trans
      (CornerV5.orthogonal (by decide) hΩ M v w).symm)
  have h := norm_add_sq_real (H01_gradient Ω (u-R u) - H01_gradient Ω (v-R v))
    (H01_gradient Ω w.val)
  have heq : H01_gradient Ω (u-R u) - H01_gradient Ω (v-R v) + H01_gradient Ω w.val =
      H01_gradient Ω u - H01_gradient Ω v := by
    dsimp [w]; simp only [map_sub]; abel
  rw [heq,he] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [h,sq_nonneg ‖H01_gradient Ω w.val‖]

theorem residual_tendsto {s : ℕ → H01 Ω} {u : H01 Ω}
    (hg : Tendsto (fun n => H01_gradient Ω (s n)) atTop (𝓝 (H01_gradient Ω u))) :
    Tendsto (fun n => H01_gradient Ω (s n - R (s n))) atTop (𝓝 (H01_gradient Ω (u-R u))) ∧
    Tendsto (fun n => H01_value Ω (s n - R (s n))) atTop (𝓝 (H01_value Ω (u-R u))) := by
  have he := squeeze_zero (fun n => norm_nonneg _)
    (fun n => residual_lip M hΩ (s n) u) (tendsto_iff_norm_sub_tendsto_zero.mp hg)
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr he,?_⟩
  obtain ⟨C,_,hc⟩ := exists_H01_poincare (by decide) Ω hΩ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (show Tendsto (fun n =>
      C * ‖H01_gradient Ω (s n-R (s n)) - H01_gradient Ω (u-R u)‖) atTop (𝓝 0) by
    simpa only [mul_zero] using he.const_mul C)
  intro n
  rw [← map_sub,← map_sub]
  exact hc _

include P in
theorem moment_limit {s : ℕ → H01 Ω} {u : H01 Ω} (z : V)
    (hg : Tendsto (fun n => H01_gradient Ω (s n)) atTop (𝓝 (H01_gradient Ω u))) :
    Tendsto (fun n => moment (s n) z) atTop (𝓝 (moment u z)) := by
  have he (w : H01 Ω) : moment w z =
      ∫ x in (Ω : Set V), ‖x-z‖^2 * ‖restrictL2 (Ω : Set V) (H01_gradient Ω w) x‖^2 := by
    apply integral_congr_ae
    filter_upwards [restrictL2_coeFn (Ω : Set V) (H01_gradient Ω w)] with x hx
    rw [hx]
  simp only [he]
  exact P.weighted_tendsto z ((restrictL2 (Ω : Set V)).continuous.continuousAt.tendsto.comp hg)

variable [Fintype ι] [Nonempty ι]
theorem weak_moment (hs : P.Sides) (hk : M.ShapeBound κ) {z : V} (hz : z ∈ Ω)
    {u : H01 Ω} {g : Lp ℝ 2 μ} (hu : Solves u g) :
    let e := u-R u
    6 * moment e z ≤ 16 * ‖H01_value Ω e‖^2 + 3*H^2*‖H01_gradient Ω e‖^2 +
      55296*κ^2 * (H^2*(6*(∫ x in (Ω : Set V), ‖x-z‖^2 * (g x)^2) +
        96 * ‖H01_gradient Ω u‖^2 + ‖H01_gradient Ω e‖^2) + ‖H01_value Ω e‖^2) := by
  obtain ⟨s,hr,hg,_⟩ := P.sequence hu
  obtain ⟨ha,hb⟩ := residual_tendsto M hΩ (s:=fun n => (s n).u) hg
  have hm := moment_limit P (s:=fun n => (s n).u - R (s n).u) z ha
  have hl := P.weighted_scalar z hr
  have he : (∫ x in (Ω : Set V), ‖x-z‖^2 * ((-g) x)^2) =
      ∫ x in (Ω : Set V), ‖x-z‖^2 * (g x)^2 := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg g] with x hx
    rw [hx,Pi.neg_apply,neg_sq]
  rw [he] at hl
  let hA := ha.norm.pow 2
  let hB := hb.norm.pow 2
  have hw := (hl.const_mul 6).add ((hg.norm.pow 2).const_mul 96)
  have hlim := ((hB.const_mul 16).add (hA.const_mul (3*H^2))).add
    ((((hw.add hA).const_mul (H^2)).add hB).const_mul (55296*κ^2))
  apply le_of_tendsto_of_tendsto (hm.const_mul 6) hlim
  filter_upwards with n
  have h := P.weighted_miranda hs (s n).smooth (s n).trace z
  rw [gradient_eq,rhs_eq] at h
  refine (smooth_moment P M hΩ hk (s n) hz).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (sq_nonneg _)) le_rfl) (by positivity))

end Assembly

end RitzPk.PlanarV5.Regular
