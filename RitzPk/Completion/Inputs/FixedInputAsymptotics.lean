import RitzPk.Completion.Inputs.Catalogue
import RitzMain.Realization.SameSequenceAsymptotics

/-! Scalar consequences for the fixed input on the same actual family.
The logarithmic power and comparison constant enter after the physical
input and family have both been chosen.  No new mesh or input is selected.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Filter
open scoped Topology ENNReal

namespace FixedInputGrowth
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {sign : SourceSign} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
  {F : StrongFamily Ω k hd sign C ell Λ ν} {u : H01 Ω}
  (h : FixedInputGrowth F u)

include h in
theorem all_nonnegative_log_powers (p : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun J =>
      (physicalEssentialSup Ω ((F.stage J).ambientOperator Ω (F.inner J) hd u)).toReal /
        (logScale ell (F.stage J).minimum)^p) atTop atTop := by
  have hlimit := same_sequence_polylog (γ := C.growth)
    (c := C.signal) (B := F.logConstant)
    (hMin := fun J => (F.stage J).minimum/ell)
    (inputNorm := fun _ => 1)
    (outputNorm := fun J =>
      (physicalEssentialSup Ω ((F.stage J).ambientOperator Ω (F.inner J) hd u)).toReal)
    C.growth_gt_one C.signal_pos F.logConstant_pos
    (fun _ _ => rfl) F.linearLog h p hp
  simpa only [logScale, mul_one] using hlimit.1

include h in
theorem all_real_log_powers (p : ℝ) :
    Tendsto (fun J =>
      (physicalEssentialSup Ω ((F.stage J).ambientOperator Ω (F.inner J) hd u)).toReal /
        (logScale ell (F.stage J).minimum)^p) atTop atTop := by
  by_cases hp : 0 ≤ p
  · exact h.all_nonnegative_log_powers p hp
  have hbase : Tendsto (fun J =>
      (physicalEssentialSup Ω ((F.stage J).ambientOperator Ω (F.inner J) hd u)).toReal)
      atTop atTop := by
    simpa only [Real.rpow_zero, div_one] using
      h.all_nonnegative_log_powers 0 (by norm_num)
  apply tendsto_atTop_mono' atTop (Eventually.of_forall ?_) hbase
  intro J
  have hlog := logScale_ge_one ell (F.stage J).minimum
  have hpos : 0 < (logScale ell (F.stage J).minimum)^p :=
    Real.rpow_pos_of_pos (by linarith) _
  have hpow : (logScale ell (F.stage J).minimum)^p ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hlog (le_of_lt (lt_of_not_ge hp))
  simpa only [div_one] using
    div_le_div_of_nonneg_left ENNReal.toReal_nonneg hpos hpow

include h in
theorem eventually_above_ratio (p A : ℝ) : ∀ᶠ J in atTop,
    A < (physicalEssentialSup Ω
      ((F.stage J).ambientOperator Ω (F.inner J) hd u)).toReal /
        (logScale ell (F.stage J).minimum)^p :=
  (h.all_real_log_powers p).eventually (eventually_gt_atTop A)

include h in
theorem eventually_above_log_multiple (p A : ℝ) : ∀ᶠ J in atTop,
    A*(logScale ell (F.stage J).minimum)^p <
      (physicalEssentialSup Ω
        ((F.stage J).ambientOperator Ω (F.inner J) hd u)).toReal := by
  filter_upwards [h.eventually_above_ratio p A] with J hJ
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos
    (lt_of_lt_of_le zero_lt_one (logScale_ge_one ell (F.stage J).minimum)) p)).mp hJ

end FixedInputGrowth
end RitzPk.Completion.Inputs
