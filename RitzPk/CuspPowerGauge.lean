import RitzPk.CuspPowerBalls

/-!
# Sharp strict-core gauge of a power cusp

Translation in one transverse coordinate prevents clearance above x^p.
At the tip this gives the sharp lower bound with coefficient one.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Cusp
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Completion Completion.Public
open scoped Topology

variable {n : ℕ} {p t : ℝ}

theorem radial_clearance {hp : 1 < p} {z : E (n+2)} (hz : z ∈ radial n p hp) :
    infDist z (frontier (radial n p hp : Set _)) ≤ (z X)^p := by
  apply le_of_not_gt
  intro h
  have hpos := Real.rpow_pos_of_pos (mem_radial.mp hz).1 p
  let a := if 0 ≤ z Y then (z X)^p else -(z X)^p
  have ha : |a| = (z X)^p := by
    unfold a
    split <;> simp only [abs_neg,abs_of_pos hpos]
  have hb : (z X)^p ≤ |z Y + a| := by
    unfold a
    split
    · exact (by linarith : (z X)^p ≤ z Y + (z X)^p).trans (le_abs_self _)
    · exact (by linarith : (z X)^p ≤ -(z Y + -(z X)^p)).trans (neg_le_abs _)
  let w : E (n+2) := z + PiLp.single 2 Y a
  have hw : w ∈ ball z (infDist z (frontier (radial n p hp : Set _))) := by
    rw [mem_ball,dist_eq_norm]
    unfold w
    rwa [add_sub_cancel_left,PiLp.norm_single,Real.norm_eq_abs,ha]
  have hm := ball_subset_of_clearance (Ω := radial n p hp)
    ⟨_,zero_frontier_radial n hp⟩ hz le_rfl hw
  have hc := (transverse_bound w Y_ne_X).trans_lt (mem_radial.mp hm).2.2
  unfold w at hc
  rw [PiLp.add_apply,PiLp.single_apply,if_pos rfl,PiLp.add_apply,PiLp.single_apply,
    if_neg X_ne_Y,add_zero] at hc
  exact hb.not_gt hc

theorem radial_gauge_lower (n : ℕ) (hp : 1 < p) (ht : 0 < t)
    (hc : (deepInterior (radial n p hp : Set (E (n+2))) t).Nonempty) :
    t^(1/p) ≤ thicknessGauge (radial n p hp) t := by
  apply le_trans _ (infDist_le_thicknessGauge (radial_bounded n hp) t (zero_frontier_radial n hp))
  apply (le_infDist hc).mpr
  intro z hz
  have hx := (mem_radial.mp hz.1).1
  have hp' := zero_lt_one.trans hp
  have he := Real.rpow_le_rpow ht.le (hz.2.le.trans (radial_clearance hz.1))
    (one_div_pos.mpr hp').le
  rw [one_div,Real.rpow_rpow_inv hx.le hp'.ne'] at he
  rw [one_div,dist_zero_left]
  exact he.trans (by
    simpa only [Real.norm_eq_abs,abs_of_pos hx] using PiLp.norm_apply_le z X)

/-- Both rates refer to nonempty strict inner cores of the original open set. -/
theorem radial_gauge (n : ℕ) (hp : 1 < p) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      (deepInterior (radial n p hp : Set (E (n+2))) t).Nonempty ∧
      t^(1/p) ≤ thicknessGauge (radial n p hp) t ∧
      thicknessGauge (radial n p hp) t ≤ C*t^(1/p) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := radial_gauge_upper n hp
  obtain ⟨ε,hε,hcore⟩ := small_deepInterior_nonempty
    ⟨_,zero_frontier_radial n hp⟩ (radial_nonempty n hp)
  exact ⟨C,min δ ε,hC,lt_min hδ hε,fun t ht ht₀ =>
    ⟨hcore t (lt_min_iff.mp ht₀).2,
      radial_gauge_lower n hp ht (hcore t (lt_min_iff.mp ht₀).2),
      h t ht (lt_min_iff.mp ht₀).1⟩⟩

end RitzPk.Cusp
