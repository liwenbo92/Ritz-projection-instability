import RitzPk.ObstacleScale
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Radial first variation on a convex body gives a flux bound without
face parameterizations. The center can be any point of the closed cell. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Inverse
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {d k : ℕ}

variable {K : Set (E d)} {f : E d → ℝ}

theorem radial_deriv (hK : IsCompact K) (hf : ContDiff ℝ 1 f) (z : E d) :
    HasDerivAt (fun t : ℝ => ∫ x in K, f (x+t • (z-x)))
      (∫ x in K, fderiv ℝ f x (z-x)) 0 := by
  let F := fun (t : ℝ) (x : E d) => f (x+t • (z-x))
  let G := fun (t : ℝ) (x : E d) => fderiv ℝ f (x+t • (z-x)) (z-x)
  have hF (t : ℝ) : Continuous (F t) := by unfold F; have := hf.continuous; fun_prop
  have hG : Continuous fun p : ℝ × E d => G p.1 p.2 := by
    exact ((hf.continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun p : ℝ × E d => p.2+p.1 • (z-p.2))).clm_apply
      (by fun_prop : Continuous fun p : ℝ × E d => z-p.2)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℝ) 1).prod hK).exists_bound_of_continuousOn
    hG.continuousOn
  have hd (x : E d) (s : ℝ) : HasDerivAt (fun t => F t x) (G s x) s := by
    have h : HasDerivAt (fun t : ℝ => x + t • (z-x)) (z-x) s := by
      simpa using (((hasDerivAt_id s).smul_const (z-x)).const_add x)
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h)
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := F) (F' := G) (x₀ := 0) (s := closedBall 0 1)
    (bound := fun _ => B) (closedBall_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).continuousOn.integrableOn_compact hK)
    (show Continuous (G 0) from hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx t ht
        exact hB (t,x) ⟨ht,hx⟩)
    (continuousOn_const.integrableOn_compact hK)
    (Eventually.of_forall fun x t _ => hd x t)).2
  simpa [G] using hh

theorem radial_nonneg (hK : IsCompact K) (hc : Convex ℝ K) (hf : ContDiff ℝ 1 f)
    (h : ∀ x ∈ K, 0 ≤ f x) {z : E d} (hz : z ∈ K) :
    (∫ x in K, fderiv ℝ f x (z-x)) ≤ d * ∫ x in K, f x := by
  let F := fun t : ℝ => (1-t)^d * ∫ x in K, f (x+t • (z-x))
  have hF : HasDerivAt F (-(d:ℝ) * (∫ x in K, f x) +
      ∫ x in K, fderiv ℝ f x (z-x)) 0 := by
    have hpow := (((hasDerivAt_id (0:ℝ)).const_sub 1).pow d)
    simpa [F,Pi.mul_def,Pi.pow_def] using hpow.mul (radial_deriv hK hf z)
  have hle : ∀ᶠ t in 𝓝[>] (0:ℝ), F (0+t) ≤ F 0 := by
    filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht ht'
    have hs : zoom (t • z) (1-t) '' K ⊆ K := by
      rintro _ ⟨x,hx,rfl⟩
      exact hc hz hx ht'.1.le (sub_nonneg.mpr ht'.2.le) (by ring)
    have hh := setIntegral_mono_set (hf.continuous.continuousOn.integrableOn_compact
      (μ:=volume) hK) (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
                          exact h x hx) (Eventually.of_forall hs)
    change (∫ x in zoom (t • z) (1-t) '' K, f x) ≤ _ at hh
    rw [zoom_integral _ _ (sub_pos.mpr ht'.2) _ hK.measurableSet] at hh
    have eq (x : E d) : zoom (t • z) (1-t) x = x+t • (z-x) := by
      change t • z + (1-t) • x = _
      rw [sub_smul,one_smul,smul_sub]
      abel
    simpa [F,eq] using hh
  have hsl : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (F (0+t)-F 0) ≤ 0 := by
    filter_upwards [hle,show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin] with t ht hp
    change t⁻¹ * (F (0+t)-F 0) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (show 0 < t from hp)).le
      (sub_nonpos.mpr ht)
  have h0 := le_of_tendsto hF.tendsto_slope_zero_right hsl
  linarith

end RitzPk.Obstacle.Inverse
