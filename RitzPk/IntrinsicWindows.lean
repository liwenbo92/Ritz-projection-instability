import RitzPk.IntrinsicBankBuild
import RitzPk.IntrinsicWindowClock
import RitzPk.Completion.Public.SuppliedInsertionEstimates

/-!
# Consecutive generations on an actual supplied family

The minimum of the new mesh is compared to the old maximum first.
Only then do we pass to the actual maximum and logarithm.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

variable {B : AffineInteriorFamily Ω κ} {P : Constants Ω ell}

theorem Bank.window (hd : 2 ≤ d) (hκ : 0 < κ) (hell : 0 < ell)
    (F : Bank B k P) {Λ ν a q : ℝ} (hΛ : 0 < Λ) (hν : 1 < ν)
    (ha : 0 < a) (hq : q < ν) (hw : Windows (supply B hκ) ell a q) :
    ∃ Z : IntrinsicCertificateFamily Ω .nonnegative P.C ell Λ ν,
      ∃ R : IntrinsicReplacementFamily B Z.toIntrinsicSchedule k,
        ∀ j, Λ*((B.mesh (R.index j)).maxDiameter)^ν ≤ (R.replace j).mesh.minDiameter := by
  obtain ⟨W⟩ := exists_clock hd (supply B hκ) ell Λ (1+ν-q) P.a a q P.τ P.β
    hell hΛ (by linarith) P.ha ha P.hτ P.hβ hw F.onset
  let Q j := F.replace (W.index j) (W.ready j) j
  have hH (j) := (Completion.Geometry.FixedChart.diameters_pos (by omega) (B.mesh (W.index j))).2
  have hpos (j) := Completion.Geometry.FixedChart.diameters_pos (by omega) (Q j).R.mesh
  have hsmall (j) : (B.mesh (W.index j)).maxDiameter ≤ ell := by
    apply SuppliedScale.size_le_unit_of_time_nonneg hell (hH j)
    change 0 ≤ Real.log (ell/(B.mesh (W.index j)).maxDiameter)
    simpa only [zero_mul] using! (le_div_iff₀ log_two_pos).mp (W.time_nonneg j)
  have hold (j) : Λ*((B.mesh (W.index j)).maxDiameter)^ν ≤ (Q j).R.mesh.minDiameter :=
    (pay_minimum (hH j) P.ha P.hτ (W.oldMinimum j) (W.hostMinimum j)).trans (Q j).lower
  have hgrade (j) : Λ*((Q j).R.mesh.maxDiameter)^ν ≤ (Q j).R.mesh.minDiameter :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos j).2.le (Q j).R.maximumUpper
      (by linarith : 0 ≤ ν)) hΛ.le).trans (hold j)
  obtain ⟨L,hL,hlog⟩ := SuppliedWindow.exists_linear_log_constant hell hΛ
    (zero_lt_one.trans hν) W.linearConstant_pos
  have hlog' (j) : logScale ell (Q j).R.mesh.minDiameter ≤ L*(1+(j:ℝ)) :=
    hlog j _ _ (hH j) (hsmall j) ((Q j).R.mesh.minDiameter_le_maxDiameter.trans
      (Q j).R.maximumUpper) (hold j) (W.linearTime j)
  have hf : Tendsto (fun j => (Q j).R.mesh.maxDiameter) atTop (𝓝 0) :=
    squeeze_zero (fun j => (hpos j).2.le) (fun j => (Q j).R.maximumUpper)
      (B.fine.comp W.cofinal)
  let Z : IntrinsicCertificateFamily Ω .nonnegative P.C ell Λ ν := {
    stage := fun j => IntrinsicStage.ofMesh (Q j).R.mesh (fun _ => k)
    inside := fun _ => le_rfl
    supportInside := fun _ => P.C.inside
    shape := fun j => (Q j).shape
    minimumPos := fun j _ => (hpos j).1
    grading := fun j _ => hgrade j
    maximumTendsToZero := hf
    logConstant := L
    logConstant_pos := hL
    linearLog := fun j _ => hlog' j
    reaction := 1
    reaction_pos := zero_lt_one
    certificate := fun j => (Q j).cert.weakenSignal (mul_one _).le
    sourceSign := fun _ j => (Q j).positive
    energy := fun hd3 j _ => (Q j).decay hd3 hell (W.time_nonneg j) (W.energyGate j) }
  let R : IntrinsicReplacementFamily B Z.toIntrinsicSchedule k := {
    index := W.index
    cofinal := W.cofinal
    replace := fun j => (Q j).R
    hostAffine := fun j => (Q j).affine
    stage_eq := fun _ => rfl }
  exact ⟨Z,R,hold⟩

end RitzPk.AffineInterior
