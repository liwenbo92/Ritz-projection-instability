import RitzPk.Completion.Public.SuppliedCofinalClock
import RitzPk.Completion.Public.SuppliedInsertionEstimates

/-!
# The actual final minimum on the single cofinal subpower sequence

The original minimum and the host-size budget are combined only after
the actual normalized-host insertion has been produced. The shortage is
sublinear in available time. All later grading pairs use this same mesh
sequence, while the explicit logarithmic growth uses its actual depth.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedCofinal
open RitzMain.Analysis.Sobolev (E)
open Filter Set AvailableScales SuppliedNormalized SuppliedInsertion
open scoped Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {B : SuppliedMappedFamily Ω} {N : NormalizedSupply B}
  {ell β : ℝ} {onset : ℕ} {C : InsertionConstants}

def logConstant (C : InsertionConstants) : ℝ :=
  3+|Real.log C.alpha|+|Real.log C.rho|

theorem logConstant_pos (C : InsertionConstants) : 0<logConstant C := by
  unfold logConstant
  positivity

theorem actual_log_bounds (hd : 2≤d) (hell : 0<ell) (W : Clock B ell β onset)
    (j : ℕ) (P : Insertion B N k C (W.index j) (W.depth j)) :
    W.time j≤logScale ell P.replacement.mesh.minDiameter ∧
    logScale ell P.replacement.mesh.minDiameter≤1+W.time j+loss W C.alpha C.rho j ∧
    logScale ell P.replacement.mesh.minDiameter≤logConstant C*W.time j := by
  have hold := Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (W.index j))
  have hμ := (Geometry.FixedChart.diameters_pos (by omega : 0<d) P.replacement.mesh).1
  have ht1 : 1 ≤ W.time j := W.lowerTime j
  have htpos : 0<W.time j := zero_lt_one.trans_le ht1
  have hHsmall : (B.mesh (W.index j)).maxDiameter≤ell :=
    SuppliedScale.size_le_unit_of_time_nonneg hell hold.2 htpos.le
  have horder : P.replacement.mesh.minDiameter≤(B.mesh (W.index j)).maxDiameter :=
    P.replacement.mesh.minDiameter_le_maxDiameter.trans P.replacement.maximumUpper
  have hsmall : P.replacement.mesh.minDiameter≤ell := horder.trans hHsmall
  have hL := SuppliedScale.logScale_eq_of_le hell hμ hsmall
  have htId : W.time j=Real.log ell-Real.log (B.mesh (W.index j)).maxDiameter := by
    change Real.log (ell/(B.mesh (W.index j)).maxDiameter)=_
    exact Real.log_div hell.ne' hold.2.ne'
  have hlogorder := Real.log_le_log hμ horder
  have hlower : W.time j≤logScale ell P.replacement.mesh.minDiameter := by
    rw [hL,Real.log_div hell.ne' hμ.ne',htId]
    linarith
  have hmin := minimum_from_old hd P
  have hlogmin := Real.log_le_log
    (mul_pos (mul_pos C.alpha_pos hold.1) (pow_pos C.rho_pos _)) hmin
  rw [Real.log_mul (mul_pos C.alpha_pos hold.1).ne' (pow_pos C.rho_pos _).ne',
    Real.log_mul C.alpha_pos.ne' hold.1.ne',Real.log_pow] at hlogmin
  have holdlog := W.subpower_log hd hell j
  rw [Real.log_div hell.ne' hold.1.ne'] at holdlog
  have hupper : logScale ell P.replacement.mesh.minDiameter≤
      1+W.time j+loss W C.alpha C.rho j := by
    rw [hL,Real.log_div hell.ne' hμ.ne']
    unfold loss
    nlinarith
  refine ⟨hlower,hupper,?_⟩
  have hn0 : 0≤(W.depth j:ℝ) := Nat.cast_nonneg _
  have hna := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log C.rho)) hn0
  have hnt := mul_le_mul_of_nonneg_right (show (W.depth j : ℝ) ≤ W.time j from W.depthBelowTime j) (abs_nonneg (Real.log C.rho))
  have hε := mul_le_mul_of_nonneg_right (excess_le_one j) htpos.le
  have hαt := mul_le_mul_of_nonneg_left ht1 (abs_nonneg (Real.log C.alpha))
  have hα := neg_le_abs (Real.log C.alpha)
  unfold loss at hupper
  unfold logConstant
  nlinarith

/-- Every fixed grading pair is eventually valid on the SAME selected
indices and actual replacements. No pair-specific reindexing occurs. -/
theorem every_grading (hd : 2≤d) (hell : 0<ell) (W : Clock B ell β onset)
    (P : ∀j,Insertion B N k C (W.index j) (W.depth j)) :
    ∀Λ ν:ℝ,0<Λ → 1<ν → ∀ᶠj in atTop,
      Λ*((P j).replacement.mesh.maxDiameter)^ν≤(P j).replacement.mesh.minDiameter := by
  intro Λ ν hΛ hν
  have ht := W.time_tendsto hd hell
  have hgap : Tendsto (fun j => (ν-1)*W.time j-loss W C.alpha C.rho j) atTop atTop :=
    linear_minus_sublinear_tendsto ht (loss_sublinear W hd hell C.alpha C.rho) (sub_pos.mpr hν)
  filter_upwards [hgap.eventually
    (eventually_ge_atTop (Real.log Λ+(ν-1)*Real.log ell))] with j hj
  have hold := Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (W.index j))
  have hnew := Geometry.FixedChart.diameters_pos (by omega : 0<d) (P j).replacement.mesh
  have hsmall := SuppliedScale.size_le_unit_of_time_nonneg hell hold.2
    (zero_le_one.trans (W.lowerTime j))
  have hmule : (P j).replacement.mesh.minDiameter≤ell :=
    ((P j).replacement.mesh.minDiameter_le_maxDiameter.trans
      (P j).replacement.maximumUpper).trans hsmall
  have hu := (actual_log_bounds hd hell W j (P j)).2.1
  rw [SuppliedScale.logScale_eq_of_le hell hnew.1 hmule,
    Real.log_div hell.ne' hnew.1.ne'] at hu
  have htId : W.time j=Real.log ell-Real.log (B.mesh (W.index j)).maxDiameter := by
    change Real.log (ell/(B.mesh (W.index j)).maxDiameter)=_
    exact Real.log_div hell.ne' hold.2.ne'
  have htarget : Real.log (Λ*((B.mesh (W.index j)).maxDiameter)^ν)≤
      Real.log (P j).replacement.mesh.minDiameter := by
    rw [Real.log_mul hΛ.ne' (Real.rpow_pos_of_pos hold.2 ν).ne',
      Real.rpow_def_of_pos hold.2,Real.log_exp]
    nlinarith
  have hphysical : Λ*((B.mesh (W.index j)).maxDiameter)^ν≤
      (P j).replacement.mesh.minDiameter := by
    have hh := Real.exp_le_exp.mpr htarget
    simpa only [Real.exp_log (mul_pos hΛ (Real.rpow_pos_of_pos hold.2 ν)),
      Real.exp_log hnew.1] using hh
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hnew.2.le (P j).replacement.maximumUpper (by linarith : 0≤ν))
      hΛ.le).trans hphysical

theorem all_log_powers (hd : 2≤d) (hell : 0<ell) (W : Clock B ell β onset)
    (P : ∀j,Insertion B N k C (W.index j) (W.depth j)) :
    ∀p:ℝ,0≤p → Tendsto (fun j => ((P j).certificate.output hd).toReal/
      (logScale ell (P j).replacement.mesh.minDiameter)^p) atTop atTop := by
  apply all_log_powers_of_weak_log (div_pos C.signal_pos C.reaction_pos) C.gamma_gt_one
    W.depth_tendsto (fun j => logScale_ge_one ell _)
  · apply SuppliedScale.weak_log_of_time_bound (W.time_tendsto hd hell)
      (logConstant_pos C) (fun j => logScale_ge_one ell _)
    exact Eventually.of_forall (fun j =>
      (actual_log_bounds hd hell W j (P j)).2.2.trans
        (mul_le_mul_of_nonneg_left (by linarith : W.time j≤2+W.time j)
          (logConstant_pos C).le))
  · intro j
    have hh := ((P j).certificate.output_bound hd C.reaction_pos).2
    convert! hh using 1 <;> simp only [Clock.depth,Clock.time] <;> ring

theorem actual_logarithmic_growth (hd : 2≤d) (hell : 0<ell) (W : Clock B ell β onset)
    (j : ℕ) (P : Insertion B N k C (W.index j) (W.depth j)) :
    ((C.signal/C.reaction)/C.gamma)*Real.exp
      ((Real.log C.gamma/logConstant C)*logScale ell P.replacement.mesh.minDiameter/
        Real.log (2+logScale ell P.replacement.mesh.minDiameter))≤
      (P.certificate.output hd).toReal := by
  have hb := actual_log_bounds hd hell W j P
  apply SuppliedScale.logarithmic_growth (zero_lt_one.trans_le (W.lowerTime j)) hb.1
    (logConstant_pos C) hb.2.2 (div_pos C.signal_pos C.reaction_pos) C.gamma_gt_one
  have hh := (P.certificate.output_bound hd C.reaction_pos).2
  convert! hh using 1 <;> simp only [Clock.depth,Clock.time] <;> ring

end RitzPk.Completion.Public.SuppliedCofinal
