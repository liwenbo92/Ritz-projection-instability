import RitzPk.ClusterV5Row
import RitzPk.IntrinsicBankBuild
import RitzPk.IntrinsicWindows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

def clusterSupply (B : Sequence Ω) (fine : CatalogueFine B) : SuppliedMappedFamily Ω where
  domain := fun _ => Ω
  mesh := fun i => (B.realization i).mesh
  inside := fun _ => le_rfl
  shape := B.shape
  shape_pos := B.shape_pos
  shapeBound := B.shapes
  faceToFace := fun i => (B.realization i).faceToFace
  individuallyBiLipschitz := fun i j => ⟨_,(B.realization i).chartBiLipschitz j⟩
  fine := fine

/-- A clock and actual rows determine one family, including the actual source functions. -/
theorem assemble_rows (hd : 2 ≤ d) (hell : 0 < ell)
    (B : Sequence Ω) (fine : CatalogueFine B) {P : Constants Ω ell}
    {Λ ν a q : ℝ} (hΛ : 0 < Λ) (hν : 1 < ν) {N : ℕ}
    (W : Clock (clusterSupply B fine) ell Λ (1+ν-q) P.a a q P.τ P.β N)
    (Q : ∀ j, Row (B.realization (W.index j)).mesh k P j) :
    ∃ F : IntrinsicStrongFamily Ω hd .nonnegative P.C ell Λ ν,
      (∀ j, F.stage j = IntrinsicStage.ofMesh (Q j).R.mesh (fun _ => k)) ∧
      (∀ j, (F.source j : E d → ℝ) = ((Q j).cert.input : E d → ℝ)) ∧
      ∀ j, Λ*((B.realization (W.index j)).mesh.maxDiameter)^ν ≤
        (Q j).R.mesh.minDiameter := by
  have hH (j) := (Completion.Geometry.FixedChart.diameters_pos (by omega) (B.realization (W.index j)).mesh).2
  have hpos (j) := Completion.Geometry.FixedChart.diameters_pos (by omega) (Q j).R.mesh
  have hsmall (j) : (B.realization (W.index j)).mesh.maxDiameter ≤ ell := by
    apply SuppliedScale.size_le_unit_of_time_nonneg hell (hH j)
    change 0 ≤ Real.log (ell/(B.realization (W.index j)).mesh.maxDiameter)
    simpa only [zero_mul] using! (le_div_iff₀ log_two_pos).mp (W.time_nonneg j)
  have hold (j) : Λ*((B.realization (W.index j)).mesh.maxDiameter)^ν ≤ (Q j).R.mesh.minDiameter :=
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
      (fine.comp W.cofinal)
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
  exact ⟨Z.toStrongFamily hd,fun _ => rfl,fun _ => rfl,hold⟩

end RitzPk.AffineInterior
