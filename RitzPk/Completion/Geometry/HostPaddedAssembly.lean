import RitzPk.Completion.Geometry.HostPaddingInterface
import RitzPk.Completion.Geometry.HostPaddingMesh
import RitzPk.Completion.Geometry.HostCutoff

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric
open scoped Classical ENNReal Distributions

variable {d : ℕ}
local instance (priority := high) decEqPaddedAssembly : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

/-- The fixed cutoff cost is charged using the original lower signal. -/
def paddingEnergyConstant (C s₀ r : ℝ) (hr : 0<r) : ℝ :=
  max C (1+‖H01_gradient (cutoffOriginDomain (d:=d) r)
    (H01_test _ (cutoffOriginTest r hr))‖/s₀)

theorem paddingEnergyConstant_pos {C s₀ r : ℝ} (hC : 0<C) (hr : 0<r) :
    0<paddingEnergyConstant (d:=d) C s₀ r hr :=
  hC.trans_le (le_max_left _ _)

/-- Construct the entire unchanged original padding record from the
actual core, final filling and physical clearance. All subordinate mesh
hypotheses are proved by the preceding actual collar construction. -/
def paddedHostFromCore (hd : 2≤d) (H : NormalizedHost d)
    (hQ : (H.refDomain:Set (E d))=interior H.chart.refCell)
    (hU : (H.U:Set (E d))=interior H.chart.cell)
    (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
    (hG : MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell))
    (L : ℝ) (hL : 0<L) (hHL : H.L≤L)
    (p : E d) (hp : p∈interior H.chart.refCell)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (r : ℝ) (hr : 0<r)
    (hball : closedBall (H.chart.forward p) (2*r)⊆(H.U:Set (E d)))
    (hcoreBall : (contractedHost H hQ hF p hp δ hδ hδ1).chart.cell⊆
      closedBall (H.chart.forward p) (r/4))
    (k : ℕ) (h s s₀ c C κR κP a κC : ℝ)
    (hh : 0<h) (hh1 : h≤1) (hs₀ : 0<s₀) (hs : s₀≤s)
    (hc : 0<c) (hC : 0<C) (hκR : 0<κR) (ha : 0<a) (hκC : 0<κC)
    (J : HostCompletion (contractedHost H hQ hF p hp δ hδ hδ1) k h s c C κR κP)
    (F : BoundaryFittedMesh H.refDomain)
    (htrace : traceFaceSets F (frontier (H.refDomain:Set (E d)))=
      traceFaceSets H.referenceMesh (frontier (H.refDomain:Set (E d))))
    (hcore : ∀ t∈J.sub.refMesh.complex.faces,
      t.image (innerHomothety p δ hδ).toAffineMap∈F.complex.faces)
    (hexterior : ∀ t∈F.complex.faces,
      (∃ u∈J.sub.refMesh.complex.faces,t=u.image (innerHomothety p δ hδ).toAffineMap) ∨
        Disjoint (convexHull ℝ (t:Set (E d)))
          (innerHomothety p δ hδ '' (H.refDomain:Set (E d))))
    (hmin : min (δ*J.sub.refMesh.minDiameter) a≤F.minDiameter)
    (hshape : F.ShapeBound (max κR κC)) :
    PaddedHostData H k h s (min (δ*c) (a*s₀))
      (paddingEnergyConstant (d:=d) C s₀ r hr) (max κR κC) (2*L^2*(max κR κC)) := by
  let Hc := contractedHost H hQ hF p hp δ hδ hδ1
  let hDU : Hc.U≤H.U := paddingCore_inside H hQ hU hF p hp δ hδ hδ1
  let S := unchangedSubdivision H F hQ hU hF hG htrace
  let z : (S.mapped.pkStage k).V :=
    ⟨H01_inclusion hDU J.z.val,
      paddingCore_dual_mem H hQ hU hF p hp δ hδ hδ1 J.sub F hcore hexterior k J.z⟩
  let w := affineExtendTest hDU J.w
  let K := Hc.chart.cell
  let Ecut := ‖H01_gradient (cutoffOriginDomain (d:=d) r)
    (H01_test _ (cutoffOriginTest r hr))‖
  let Cnew := paddingEnergyConstant (d:=d) C s₀ r hr
  have hCC : C≤Cnew := le_max_left _ _
  have hκ : 0≤max κR κC := hκR.le.trans (le_max_left _ _)
  have hspos : 0<s := hs₀.trans_le hs
  have hunit : eLpNorm (w:E d→ℝ) ∞ (volume.restrict (H.U:Set (E d)))=1 :=
    (affineExtendTest_eLpNorm hDU J.w ∞).trans J.unit
  have hsourceK : tsupport (w:E d→ℝ)⊆K := by
    intro x hx
    rw [show K = _ from Hc.physEq]
    exact subset_closure (J.w.tsupport_subset hx)
  have hKinside : K⊆(H.U:Set (E d)) :=
    affineCore_compact_inside H hF (innerHomothety p δ hδ)
      (innerHomothety_inside H hp hδ hδ1) hU
  let Jnew : HostCompletion H k h s (min (δ*c) (a*s₀)) Cnew
      (max κR κC) (2*L^2*(max κR κC)) := {
    sub := S
    shapeRef := hshape
    shapePhys := by
      have hb := subdivision_shape H F hQ hU hF hG (by omega : 0<d) hshape
      intro i
      have hsq := (sq_le_sq₀ H.Lpos.le hL.le).mpr hHL
      exact ⟨(hb i).1,(hb i).2.trans (by
        nlinarith [mul_le_mul_of_nonneg_right hsq hκ])⟩
    w := w
    z := z
    unit := hunit
    signal := by
      change s/2≤H01_dirichlet H.U (H01_test H.U (affineExtendTest hDU J.w))
        (H01_inclusion hDU J.z.val)
      rw [affineExtendTest_H01]
      simpa only [H01_dirichlet,H01_inclusion_gradient] using J.signal
    sourceEnergy := by
      rw [affineExtendTest_gradient]
      exact J.sourceEnergy.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC hspos.le) hh.le)
    minReference := by
      have hcal := padding_minimum_calibration hδ ha hc hs₀ hh hh1 hs
      have hcoreMin := mul_le_mul_of_nonneg_left J.minReference hδ.le
      exact hcal.trans ((min_le_min_right a hcoreMin).trans hmin)
    reaction := by
      intro v hv
      have hb := paddingCore_reaction H hQ hU hF p hp δ hδ hδ1 J.sub F hcore
        k J.z.val hC.le J.reaction v hv
      exact hb.trans (mul_le_mul_of_nonneg_right hCC ENNReal.toReal_nonneg) }
  have peak := smoothTest_unit_bounds_peak H.U w hunit
  let σ := Classical.choose peak.2
  have peakσ := Classical.choose_spec peak.2
  refine {
    signed := Jnew
    core := K
    coreCompact := Hc.chart.compactCell
    coreInside := hKinside
    outerSupport := closedBall (H.chart.forward p) r
    outerCompact := isCompact_closedBall _ _
    outerInside := (closedBall_subset_closedBall (by linarith : r≤2*r)).trans hball
    sourceCore := hsourceK
    dualCore := inclusion_supported hDU J.z.val K (by
      rw [show K = _ from Hc.physEq]
      exact subset_closure)
    cutoff := hostBallCutoff H.U (H.chart.forward p) r hr hball
    cutoffRange := hostBallCutoff_range H.U (H.chart.forward p) r hr hball
    cutoffOne := ?_
    sourceOuter := hsourceK.trans (hcoreBall.trans
      (closedBall_subset_closedBall (by linarith : r/4≤r)))
    cutoffOuter := hostBallCutoff_support H.U (H.chart.forward p) r hr hball
    cutoffFlat := ?_
    cutoffEnergy := ?_
    sourceBound := peak.1
    σ := σ
    signUnit := peakσ.1
    signedPeak := peakσ.2 }
  · intro y hy
    exact hostBallCutoff_one H.U (H.chart.forward p) r hr hball
      ((closedBall_subset_closedBall (by linarith : r/4≤r/2)) (hcoreBall hy))
  · filter_upwards [hostBallCutoff_flat H.U (H.chart.forward p) r hr hball] with y hy hyK
    exact hy (hcoreBall hyK)
  · rw [hostBallCutoff_energy hd H.U (H.chart.forward p) r hr hball]
    have hb : Ecut≤(1+Ecut/s₀)*s/h := fixed_energy_charged (norm_nonneg _) hs₀ hs hh hh1
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C (1+Ecut/s₀)) hspos.le) hh.le)

end RitzPk.Completion.Geometry.Host
