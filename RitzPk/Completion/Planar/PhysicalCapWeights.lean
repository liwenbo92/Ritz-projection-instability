import RitzPk.Completion.Planar.FiniteTrialLeading

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def physicalCapEtaWindow (alpha : ℝ) : ℝ :=
  min (1/2) (3*(2/3-alpha)/(4*(1-alpha)))

theorem physicalCapEtaWindow_positive (ha' : alpha < 2/3) :
    0 < physicalCapEtaWindow alpha := by
  unfold physicalCapEtaWindow
  apply lt_min (by norm_num)
  apply div_pos
  · exact mul_pos (by norm_num) (sub_pos.mpr ha')
  · linarith

theorem physicalLongHeightFactor_lower (ha' : alpha < 2/3)
    (eta : ℝ) (heta : eta ≤ physicalCapEtaWindow alpha) :
    (2/3-alpha)/2 ≤ physicalLongHeightFactor alpha eta := by
  have hd : 0 < 4*(1-alpha) := by linarith
  have he : eta ≤ 3*(2/3-alpha)/(4*(1-alpha)) :=
    heta.trans (min_le_right _ _)
  have hm := (le_div_iff₀ hd).mp he
  unfold physicalLongHeightFactor
  nlinarith

theorem physical_normal_weight_U (hp : Positive alpha p) :
    p.u/physicalEdgeHeight alpha p.u p.eta 1 =
      (1+(RitzPk.PlanarGeometry.s p.u+p.u)^2)/
        (alpha+(1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u))) := by
  have hd : 0 < 1-alpha := by linarith [hp.alpha_lt]
  have hR : 0 < 1-(RitzPk.PlanarGeometry.s p.u+p.u) := by
    unfold RitzPk.PlanarGeometry.s
    linarith [hp.u_lt]
  have hn : 0 < alpha+(1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u)) :=
    add_pos hp.alpha_pos (mul_pos (mul_pos hd hp.eta_pos) hR)
  have hL : 0 < 1+(RitzPk.PlanarGeometry.s p.u+p.u)^2 := by positivity
  rw [physicalEdgeHeight_formula hp]
  change p.u/(p.u*(alpha+(1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u)))/
    (1+(RitzPk.PlanarGeometry.s p.u+p.u)^2)) = _
  field_simp [hp.u_pos.ne',hn.ne',hL.ne'] <;> ring

theorem physical_normal_weight_V (hp : Positive alpha p) :
    p.u/physicalEdgeHeight alpha p.u p.eta 2 =
      10*(1-p.u)/(9*physicalLongHeightFactor alpha p.eta) := by
  have hu1 : 0 < 1-p.u := by linarith [hp.u_lt]
  have hm : 0 < physicalLongHeightFactor alpha p.eta := hp.star_margin
  rw [physicalEdgeHeight_formula hp]
  change p.u/(9*p.u*physicalLongHeightFactor alpha p.eta/(10*(1-p.u))) = _
  field_simp [hp.u_pos.ne',hu1.ne',hm.ne'] <;> ring

theorem physical_normal_weight_U_bound (hp : Positive alpha p) :
    p.u/physicalEdgeHeight alpha p.u p.eta 1 ≤ 2/alpha := by
  have ha := hp.alpha_pos
  have hd : 0 ≤ 1-alpha := by linarith [hp.alpha_lt]
  have hR0 : 0 ≤ RitzPk.PlanarGeometry.s p.u+p.u := by
    unfold RitzPk.PlanarGeometry.s
    linarith [hp.u_pos]
  have hR1 : RitzPk.PlanarGeometry.s p.u+p.u ≤ 1 := by
    unfold RitzPk.PlanarGeometry.s
    linarith [hp.u_lt]
  have hn0 : 0 ≤ (1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u)) :=
    mul_nonneg (mul_nonneg hd hp.eta_pos.le) (sub_nonneg.mpr hR1)
  have hn : 0 < alpha+(1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u)) := by linarith
  have hL : 1+(RitzPk.PlanarGeometry.s p.u+p.u)^2 ≤ 2 := by nlinarith
  rw [physical_normal_weight_U hp]
  apply (div_le_div_iff₀ hn ha).mpr
  nlinarith [mul_le_mul_of_nonneg_right hL ha.le]

theorem physical_normal_weight_V_bound (hp : Positive alpha p)
    (heta : p.eta ≤ physicalCapEtaWindow alpha) :
    p.u/physicalEdgeHeight alpha p.u p.eta 2 ≤ 20/(9*(2/3-alpha)) := by
  have hb : 0 < 2/3-alpha := by linarith [hp.alpha_lt]
  have hm : 0 < physicalLongHeightFactor alpha p.eta := hp.star_margin
  have hhalf := physicalLongHeightFactor_lower hp.alpha_lt p.eta heta
  rw [physical_normal_weight_V hp]
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hm) (mul_pos (by norm_num) hb)).mpr
  have hu := hp.u_pos
  nlinarith [mul_nonneg hu.le hb.le]

theorem physical_short_inverse_weight_bound (hp : Positive alpha p)
    (heta : p.eta ≤ physicalCapEtaWindow alpha) :
    (physicalEdgeHeight alpha p.u p.eta 3)⁻¹ ≤ 2/(1-alpha) := by
  have hd : 0 < 1-alpha := by linarith [hp.alpha_lt]
  have he : p.eta ≤ 1/2 := heta.trans (min_le_left _ _)
  have he1 : 0 < 1-p.eta := by linarith
  rw [physicalEdgeHeight_formula hp]
  change ((1-alpha)*(1-p.eta))⁻¹ ≤ 2/(1-alpha)
  rw [← one_div]
  apply (div_le_div_iff₀ (mul_pos hd he1) hd).mpr
  have h := mul_le_mul_of_nonneg_left he hd.le
  nlinarith

/-- The finite set of relevant normal weights is controlled at the
eta choice, independently of u,zeta,epsilon. The original divergent
characteristic weight is not falsely asserted bounded. -/
theorem physical_trial_normal_weights_bound (hp : Positive alpha p)
    (heta : p.eta ≤ physicalCapEtaWindow alpha) :
    p.u/physicalEdgeHeight alpha p.u p.eta 1 ≤ 2/alpha ∧
    p.u/physicalEdgeHeight alpha p.u p.eta 2 ≤ 20/(9*(2/3-alpha)) ∧
    (physicalEdgeHeight alpha p.u p.eta 3)⁻¹ ≤ 2/(1-alpha) :=
  ⟨physical_normal_weight_U_bound hp,physical_normal_weight_V_bound hp heta,
    physical_short_inverse_weight_bound hp heta⟩

end RitzPk.Completion.Planar
