import RitzPk.IntrinsicBank
import RitzPk.Completion.Public.SuppliedCofinalEstimates

/-!
# Sparse selections on the actual mixed spaces

Adapt the supplied cofinal loss inequalities to an intrinsic replacement.
Only the min-max bounds of the row enter the argument.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

open Completion.Public.SuppliedCofinal
variable {B : AffineInteriorFamily Ω κ} {hκ : 0 < κ} {β : ℝ}
    {onset : ℕ} {C : Constants Ω ell}

def logConstant (C : Constants Ω ell) : ℝ :=
  3+|Real.log C.a|+|Real.log C.τ|

theorem logConstant_pos (C : Constants Ω ell) : 0<logConstant C := by
  unfold logConstant
  positivity

theorem actual_log_bounds (hd : 2≤d) (hell : 0<ell) (W : SuppliedCofinal.Clock (supply B hκ) ell β onset)
    (j : ℕ) (P : Row (B.mesh (W.index j)) k C (W.depth j)) :
    W.time j≤logScale ell P.R.mesh.minDiameter ∧
    logScale ell P.R.mesh.minDiameter≤1+W.time j+loss W C.a C.τ j ∧
    logScale ell P.R.mesh.minDiameter≤logConstant C*W.time j := by
  have hold := Completion.Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (W.index j))
  have hμ := (Completion.Geometry.FixedChart.diameters_pos (by omega : 0<d) P.R.mesh).1
  have ht1 : 1 ≤ W.time j := W.lowerTime j
  have htpos : 0<W.time j := zero_lt_one.trans_le ht1
  have hHsmall : (B.mesh (W.index j)).maxDiameter≤ell :=
    SuppliedScale.size_le_unit_of_time_nonneg hell hold.2 htpos.le
  have horder : P.R.mesh.minDiameter≤(B.mesh (W.index j)).maxDiameter :=
    P.R.mesh.minDiameter_le_maxDiameter.trans P.R.maximumUpper
  have hsmall : P.R.mesh.minDiameter≤ell := horder.trans hHsmall
  have hL := SuppliedScale.logScale_eq_of_le hell hμ hsmall
  have htId : W.time j=Real.log ell-Real.log (B.mesh (W.index j)).maxDiameter := by
    change Real.log (ell/(B.mesh (W.index j)).maxDiameter)=_
    exact Real.log_div hell.ne' hold.2.ne'
  have hlogorder := Real.log_le_log hμ horder
  have hlower : W.time j≤logScale ell P.R.mesh.minDiameter := by
    rw [hL,Real.log_div hell.ne' hμ.ne',htId]
    linarith
  have hmin := P.lower
  have hlogmin := Real.log_le_log
    (mul_pos (mul_pos C.ha hold.1) (pow_pos C.hτ _)) hmin
  rw [Real.log_mul (mul_pos C.ha hold.1).ne' (pow_pos C.hτ _).ne',
    Real.log_mul C.ha.ne' hold.1.ne',Real.log_pow] at hlogmin
  have holdlog := W.subpower_log hd hell j
  change Real.log (ell/(B.mesh (W.index j)).minDiameter) ≤ (1+excess j)*W.time j at holdlog
  rw [Real.log_div hell.ne' hold.1.ne'] at holdlog
  have hupper : logScale ell P.R.mesh.minDiameter≤
      1+W.time j+loss W C.a C.τ j := by
    rw [hL,Real.log_div hell.ne' hμ.ne']
    unfold loss
    nlinarith
  refine ⟨hlower,hupper,?_⟩
  have hn0 : 0≤(W.depth j:ℝ) := Nat.cast_nonneg _
  have hna := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log C.τ)) hn0
  have hnt := mul_le_mul_of_nonneg_right (show (W.depth j : ℝ) ≤ W.time j from W.depthBelowTime j) (abs_nonneg (Real.log C.τ))
  have hε := mul_le_mul_of_nonneg_right (excess_le_one j) htpos.le
  have hαt := mul_le_mul_of_nonneg_left ht1 (abs_nonneg (Real.log C.a))
  have hα := neg_le_abs (Real.log C.a)
  unfold loss at hupper
  unfold logConstant
  nlinarith

/-- Every fixed grading pair is eventually valid on the SAME selected
indices and actual replacements. No pair-specific reindexing occurs. -/
theorem every_grading (hd : 2≤d) (hell : 0<ell) (W : SuppliedCofinal.Clock (supply B hκ) ell β onset)
    (P : ∀j,Row (B.mesh (W.index j)) k C (W.depth j)) :
    ∀Λ ν:ℝ,0<Λ → 1<ν → ∀ᶠj in atTop,
      Λ*((P j).R.mesh.maxDiameter)^ν≤(P j).R.mesh.minDiameter := by
  intro Λ ν hΛ hν
  have ht := W.time_tendsto hd hell
  have hgap : Tendsto (fun j => (ν-1)*W.time j-loss W C.a C.τ j) atTop atTop :=
    linear_minus_sublinear_tendsto ht (loss_sublinear W hd hell C.a C.τ) (sub_pos.mpr hν)
  filter_upwards [hgap.eventually
    (eventually_ge_atTop (Real.log Λ+(ν-1)*Real.log ell))] with j hj
  have hold := Completion.Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (W.index j))
  have hnew := Completion.Geometry.FixedChart.diameters_pos (by omega : 0<d) (P j).R.mesh
  have hsmall := SuppliedScale.size_le_unit_of_time_nonneg hell hold.2
    (zero_le_one.trans (W.lowerTime j))
  have hmule : (P j).R.mesh.minDiameter≤ell :=
    ((P j).R.mesh.minDiameter_le_maxDiameter.trans
      (P j).R.maximumUpper).trans hsmall
  have hu := (actual_log_bounds hd hell W j (P j)).2.1
  rw [SuppliedScale.logScale_eq_of_le hell hnew.1 hmule,
    Real.log_div hell.ne' hnew.1.ne'] at hu
  have htId : W.time j=Real.log ell-Real.log (B.mesh (W.index j)).maxDiameter := by
    change Real.log (ell/(B.mesh (W.index j)).maxDiameter)=_
    exact Real.log_div hell.ne' hold.2.ne'
  have htarget : Real.log (Λ*((B.mesh (W.index j)).maxDiameter)^ν)≤
      Real.log (P j).R.mesh.minDiameter := by
    rw [Real.log_mul hΛ.ne' (Real.rpow_pos_of_pos hold.2 ν).ne',
      Real.rpow_def_of_pos hold.2,Real.log_exp]
    nlinarith
  have hphysical : Λ*((B.mesh (W.index j)).maxDiameter)^ν≤
      (P j).R.mesh.minDiameter := by
    have hh := Real.exp_le_exp.mpr htarget
    simpa only [Real.exp_log (mul_pos hΛ (Real.rpow_pos_of_pos hold.2 ν)),
      Real.exp_log hnew.1] using hh
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hnew.2.le (P j).R.maximumUpper (by linarith : 0≤ν))
      hΛ.le).trans hphysical

theorem all_log_powers (hd : 2≤d) (hell : 0<ell) (W : SuppliedCofinal.Clock (supply B hκ) ell β onset)
    (P : ∀j,Row (B.mesh (W.index j)) k C (W.depth j)) :
    ∀p:ℝ,0≤p → Tendsto (fun j => ((P j).cert.output hd).toReal/
      (logScale ell (P j).R.mesh.minDiameter)^p) atTop atTop := by
  apply all_log_powers_of_weak_log C.C.signal_pos C.C.growth_gt_one
    W.depth_tendsto (fun j => logScale_ge_one ell _)
  · apply SuppliedScale.weak_log_of_time_bound (W.time_tendsto hd hell)
      (logConstant_pos C) (fun j => logScale_ge_one ell _)
    exact Eventually.of_forall (fun j =>
      (actual_log_bounds hd hell W j (P j)).2.2.trans
        (mul_le_mul_of_nonneg_left (by linarith : W.time j≤2+W.time j)
          (logConstant_pos C).le))
  · intro j
    exact (P j).growth hd

theorem actual_logarithmic_growth (hd : 2≤d) (hell : 0<ell) (W : SuppliedCofinal.Clock (supply B hκ) ell β onset)
    (j : ℕ) (P : Row (B.mesh (W.index j)) k C (W.depth j)) :
    (C.C.signal/C.C.growth)*Real.exp
      ((Real.log C.C.growth/logConstant C)*logScale ell P.R.mesh.minDiameter/
        Real.log (2+logScale ell P.R.mesh.minDiameter))≤
      (P.cert.output hd).toReal := by
  have hb := actual_log_bounds hd hell W j P
  apply SuppliedScale.logarithmic_growth (zero_lt_one.trans_le (W.lowerTime j)) hb.1
    (logConstant_pos C) hb.2.2 C.C.signal_pos C.C.growth_gt_one
  exact P.growth hd

end RitzPk.AffineInterior
