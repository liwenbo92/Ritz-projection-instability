import RitzPk.LocalEmbedding

/-!
# The gradient cost of geometric amplification in the plane

We first keep the exact logarithm and then allow a linear upper bound.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open RitzPk.Completion RitzPk.Completion.Geometry.FixedChart
variable {k : ℕ} {M : MappedMesh Ω} {c : ℝ}

theorem growth_dominates {s g b : ℝ} (hs : 0 < s) (hb : 1 < b) (hbg : b < g) :
    ∀ᶠ j : ℕ in atTop, b^j ≤ s*g^j / Real.sqrt (1 + (j:ℝ)) := by
  have hb' := zero_lt_one.trans hb
  have hg := hb'.trans hbg
  have h := (abs_of_pos (div_pos hb' hg)).trans_lt ((div_lt_one hg).mpr hbg)
  have hz : Tendsto (fun j : ℕ => (1+(j:ℝ)) * (b/g)^j) atTop (𝓝 0) := by
    simpa only [add_mul,one_mul,pow_zero,pow_one,zero_add] using
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 h).add
        (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 h)
  filter_upwards [hz.eventually (gt_mem_nhds hs)] with j hj
  simp only [div_pow] at hj
  have h₁ : Real.sqrt (1 + (j:ℝ)) ≤ 1 + j := by
    have h₂ : 0 ≤ (j:ℝ) := by positivity
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  rw [← mul_div_assoc] at hj
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
    ((div_lt_iff₀ (by positivity)).mp hj).le

theorem growth_cost {N s g C D : ℝ} (hs : 0 < s) (hg : 1 < g)
    (hC : 0 < C) (hD : 0 < D) (j : ℕ) {L : ℝ} (hl : 0 < L)
    (hL : L ≤ D*(1+(j:ℝ))) (hout : s*g^j ≤ C * Real.sqrt L * N) :
    s*g^j / (C * Real.sqrt L) ≤ N ∧
      (s/(C*Real.sqrt D))*g^j / Real.sqrt (1+(j:ℝ)) ≤ N := by
  have hg' := zero_lt_one.trans hg
  have h₁ := (div_le_iff₀' (by positivity)).mpr hout
  refine ⟨h₁, le_trans ?_ h₁⟩
  rw [div_mul_eq_mul_div,div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [mul_assoc, ← Real.sqrt_mul hD.le]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL) hC.le

variable {U : TopologicalSpace.Opens (E 2)} {ell : ℝ}

theorem LocalBound.planar_solve {M : MappedMesh U} (h : LocalBound M k c)
    (hc : 0 < c) (hl : 0 < ell) (u : H01 U) :
    physicalEssentialSup U (mappedRitz (by decide) k M u) ≠ ⊤ ∧
    (physicalEssentialSup U (mappedRitz (by decide) k M u)).toReal ≤
      cost U ell c * Real.sqrt (logScale ell M.minDiameter) * ‖H01_gradient U u‖ := by
  have he := h.planar hc hl _ (mappedRitz_variational (by decide) k M u).1
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_left (contraction (by decide) k M u)
    (mul_nonneg (cost_pos U ell hc).le (Real.sqrt_nonneg _)))⟩

theorem gradient_cost (M : ℕ → MappedMesh U) (u : ℕ → H01 U) {C D s g : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hg : 1 < g)
    (hL : ∀ᶠ j in atTop, logScale ell (M j).minDiameter ≤ D*(1+(j:ℝ)))
    (hR : ∀ᶠ j in atTop, s*g^j ≤ (physicalEssentialSup U
        (mappedRitz (by decide) k (M j) (u j))).toReal)
    (hB : ∀ᶠ j in atTop, (physicalEssentialSup U
        (mappedRitz (by decide) k (M j) (u j))).toReal ≤
          C * Real.sqrt (logScale ell (M j).minDiameter) * ‖H01_gradient U (u j)‖) :
    (∀ᶠ j in atTop,
      s*g^j / (C * Real.sqrt (logScale ell (M j).minDiameter)) ≤ ‖H01_gradient U (u j)‖ ∧
      (s/(C*Real.sqrt D))*g^j / Real.sqrt (1+(j:ℝ)) ≤ ‖H01_gradient U (u j)‖) ∧
    (∀ b : ℝ, 1 < b → b < g → ∀ᶠ j in atTop, b^j ≤ ‖H01_gradient U (u j)‖) ∧
    Tendsto (fun j => ‖H01_gradient U (u j)‖) atTop atTop := by
  have he := (hL.and (hR.and hB)).mono (fun j hj =>
    growth_cost hs hg hC hD j (zero_lt_one.trans_le (logScale_ge_one _ _)) hj.1
      (hj.2.1.trans hj.2.2))
  have hx (b : ℝ) (hb : 1 < b) (hbg : b < g) :
      ∀ᶠ j in atTop, b^j ≤ ‖H01_gradient U (u j)‖ := by
    filter_upwards [he,growth_dominates (by positivity : 0 < s/(C*Real.sqrt D)) hb hbg]
      with j hj hb'
    exact hb'.trans hj.2
  obtain ⟨b,hb,hbg⟩ := exists_between hg
  exact ⟨he,hx,tendsto_atTop_mono' atTop (hx b hb hbg) (tendsto_pow_atTop_atTop_of_one_lt hb)⟩

end RitzPk.LocalEnergy
