import V09Audit.Ratio

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace RitzPk.Resolution.V09.Window
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Set MeasureTheory Metric Filter
open Completion.Public.SuppliedNormalized
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {A : AffineBasis (Fin (d+1)) ℝ (E d)} {L : ℝ} {K : Set (E d)}
  {hd : 2 ≤ d} {P : InsertionConstants} {l Λ ν a r δ : ℝ}

variable {X : ℕ → Host A L K}

theorem limit (hd : 2 ≤ d) (hf : Tendsto (fun i => (X i).H) atTop (𝓝 0))
    (hr : Tendsto (fun j => ratio (X j)) atTop (𝓝 1))
    (Y : ∀ i, Work hd k P l (X i) (layers (X i))) :
    Tendsto (fun j => sizeLog (X j) (Y j).Y / (X j).t) atTop (𝓝 1) := by
  have ht : Tendsto (fun i => (X i).t) atTop atTop :=
    SuppliedScale.time_tendsto one_pos (fun i => (range (X i) hd).2.2) hf
  have hc := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ht).const_mul (1-Real.log P.alpha)
  have hh := (hr.add hc).add ((SuppliedScale.depth_sublinear ht).mul_const (-Real.log P.rho))
  rw [mul_zero,zero_mul,add_zero,add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [hf.eventually (gt_mem_nhds one_pos),
      ht.eventually (eventually_gt_atTop 0)] with j h1 h2
    exact (one_le_div h2).mpr (sizes (X j) h1 (Y j)).1
  filter_upwards [hf.eventually (gt_mem_nhds one_pos),
    ht.eventually (eventually_gt_atTop 0)] with j h1 h2
  apply (div_le_div_of_nonneg_right (sizes (X j) h1 (Y j)).2 h2.le).trans
  simp only [ratio,layers,Function.comp_apply,div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem eventually_grade (hd : 2 ≤ d) (hf : Tendsto (fun i => (X i).H) atTop (𝓝 0))
    (Y : ∀ i, OneHostReplacement (X i).R.mesh)
    (hz : Tendsto (fun j => sizeLog (X j) (Y j) / (X j).t) atTop (𝓝 1))
    (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∀ᶠ j in atTop, Λ*(Y j).mesh.maxDiameter^ν ≤ (Y j).mesh.minDiameter := by
  have ht : Tendsto (fun i => (X i).t) atTop atTop :=
    SuppliedScale.time_tendsto one_pos (fun i => (range (X i) hd).2.2) hf
  have hh := hz.add (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ht).const_mul (Real.log Λ))
  rw [mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hν),ht.eventually (eventually_gt_atTop 0)] with j hj ht'
  have hH := (range (X j) hd).2.2
  have hμ := (FixedChart.diameters_pos (by omega : 0 < d) (Y j).mesh).1
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (FixedChart.diameters_pos (by omega : 0 < d) (Y j).mesh).2.le
    (Y j).maximumUpper (zero_lt_one.trans hν).le) hΛ.le).trans
  change sizeLog (X j) (Y j)/(X j).t + Real.log Λ * ((X j).t)⁻¹ < ν at hj
  rw [← div_eq_mul_inv,← add_div,div_lt_iff₀ ht',sizeLog,Host.t,one_div,Real.log_inv] at hj
  rw [← Real.log_le_log_iff (mul_pos hΛ (Real.rpow_pos_of_pos hH ν)) hμ,
    Real.log_mul hΛ.ne' (Real.rpow_pos_of_pos hH ν).ne',Real.log_rpow hH]
  linarith only [hj,neg_le_abs (Real.log (Y j).mesh.minDiameter)]

theorem necessary (hd : 2 ≤ d) (hf : Tendsto (fun i => (X i).H) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (Y : ∀ i, OneHostReplacement (X (φ i)).R.mesh)
    (hg : ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∀ᶠ j in atTop, Λ*(Y j).mesh.maxDiameter^ν ≤ (Y j).mesh.minDiameter) :
    ∀ p : ℝ, 1 < p → ∀ N : ℕ, ∃ i, N ≤ i ∧ ratio (X i) ≤ p := by
  intro p hp N
  have h : 0 < (2:ℝ)^p := by positivity
  obtain ⟨j,h1,h2,h3⟩ := ((hg _ p h hp).and ((hφ.eventually (eventually_ge_atTop N)).and
    ((hf.comp hφ).eventually (gt_mem_nhds one_pos)))).exists
  obtain ⟨hm,hle,hH⟩ := range (X (φ j)) hd
  have ho := (Y j).grading_converse _ p h.le (zero_lt_one.trans hp).le hH.le h1
  rw [← Real.mul_rpow (by norm_num) (by positivity),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ho
  refine ⟨φ j,h2,((logRatio_bounds hm hle h3).2 p).mpr ?_⟩
  simpa only [div_one] using ho

end RitzPk.Resolution.V09.Window
end
