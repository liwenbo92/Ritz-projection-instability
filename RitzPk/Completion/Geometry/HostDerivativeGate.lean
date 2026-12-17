import RitzPk.Completion.Geometry.HostChartTransport
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Convex.Measure

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Topology

variable {d : ℕ}

/-- The literal maps agree with both inverse identities on actual
neighborhoods of interior points. -/
theorem inverse_comp_forward_eventually (T : MappedCell d) {p : E d}
    (hp : p ∈ interior T.refCell) :
    T.inverse ∘ T.forward =ᶠ[𝓝 p] id := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hp] with y hy
  exact T.leftInverse hy

theorem forward_comp_inverse_eventually (T : MappedCell d) {x : E d}
    (hx : x ∈ interior T.cell) :
    T.forward ∘ T.inverse =ᶠ[𝓝 x] id := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact T.rightInverse hy

/-- Actual invertible derivative at a simultaneous ordinary
differentiability point. The inverse is the derivative of the original
inverse map, and both operator norms retain the original chart bound. -/
theorem inverse_derivative_of_differentiable (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) {p : E d}
    (hp : p ∈ interior T.refCell) (hFp : T.forward p ∈ interior T.cell)
    (hf : DifferentiableAt ℝ T.forward p)
    (hg : DifferentiableAt ℝ T.inverse (T.forward p)) :
    ∃ A : E d ≃L[ℝ] E d,
      HasFDerivAt T.forward A.toContinuousLinearMap p ∧
      HasFDerivAt T.inverse A.symm.toContinuousLinearMap (T.forward p) ∧
      ‖A.toContinuousLinearMap‖ ≤ L ∧ ‖A.symm.toContinuousLinearMap‖ ≤ L := by
  let F' := fderiv ℝ T.forward p
  let G' := fderiv ℝ T.inverse (T.forward p)
  have hGF : G'.comp F' = ContinuousLinearMap.id ℝ (E d) := by
    have hcomp := hg.hasFDerivAt.comp p hf.hasFDerivAt
    have hid := (hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq
      (inverse_comp_forward_eventually T hp)
    exact hcomp.unique hid
  have hfAt : HasFDerivAt T.forward F' (T.inverse (T.forward p)) := by
    rw [T.leftInverse (interior_subset hp)]
    exact hf.hasFDerivAt
  have hFG : F'.comp G' = ContinuousLinearMap.id ℝ (E d) := by
    have hcomp := hfAt.comp (T.forward p) hg.hasFDerivAt
    have hid := (hasFDerivAt_id (𝕜 := ℝ) (T.forward p)).congr_of_eventuallyEq
      (forward_comp_inverse_eventually T hFp)
    exact hcomp.unique hid
  let A : E d ≃L[ℝ] E d := ContinuousLinearEquiv.equivOfInverse F' G'
    (fun v => by
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
        congrArg (fun K : E d →L[ℝ] E d => K v) hGF)
    (fun v => by
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
        congrArg (fun K : E d →L[ℝ] E d => K v) hFG)
  have hAF : A.toContinuousLinearMap = F' := by ext v; rfl
  have hAG : A.symm.toContinuousLinearMap = G' := by ext v; rfl
  refine ⟨A,?_,?_,?_,?_⟩
  · rw [hAF]
    exact hf.hasFDerivAt
  · rw [hAG]
    exact hg.hasFDerivAt
  · rw [hAF]
    exact hf.hasFDerivAt.le_of_lipschitzOn (mem_interior_iff_mem_nhds.mp hp)
      (closedCell_forward_lipschitz T hL)
  · rw [hAG]
    exact hg.hasFDerivAt.le_of_lipschitzOn (mem_interior_iff_mem_nhds.mp hFp)
      (closedCell_inverse_lipschitz T hL)

/-- Reference Rademacher gate stated as an implication on the complete
closed cell. Boundary differentiability is not silently asserted. -/
theorem closedCell_ae_forward_differentiable (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) :
    ∀ᵐ p ∂volume.restrict T.refCell,
      p ∈ interior T.refCell → DifferentiableAt ℝ T.forward p := by
  filter_upwards [(closedCell_forward_lipschitz T hL).ae_differentiableWithinAt
    (μ := volume) (chart_ref_compact T).measurableSet] with p hp hpInt
  exact hp.differentiableAt (mem_interior_iff_mem_nhds.mp hpInt)

theorem closedCell_ae_inverse_differentiable (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) :
    ∀ᵐ x ∂volume.restrict T.cell,
      x ∈ interior T.cell → DifferentiableAt ℝ T.inverse x := by
  filter_upwards [(closedCell_inverse_lipschitz T hL).ae_differentiableWithinAt
    (μ := volume) T.compactCell.measurableSet] with x hx hxInt
  exact hx.differentiableAt (mem_interior_iff_mem_nhds.mp hxInt)

/-- Physical a.e. actual inverse-derivative identities. Null transport
is what couples the two Rademacher full-measure sets. -/
theorem closedCell_ae_inverse_derivative (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L)
    (hInterior : MapsTo T.inverse (interior T.cell) (interior T.refCell)) :
    ∀ᵐ x ∂volume.restrict (interior T.cell),
      ∃ A : E d ≃L[ℝ] E d,
        HasFDerivAt T.forward A.toContinuousLinearMap (T.inverse x) ∧
        HasFDerivAt T.inverse A.symm.toContinuousLinearMap x ∧
        ‖A.toContinuousLinearMap‖ ≤ L ∧ ‖A.symm.toContinuousLinearMap‖ ≤ L := by
  have hforward := (closedCell_ae_inverse T hL
    (closedCell_ae_forward_differentiable T hL)).filter_mono
      (ae_mono (Measure.restrict_mono_set volume interior_subset))
  have hinverse := (closedCell_ae_inverse_differentiable T hL).filter_mono
    (ae_mono (Measure.restrict_mono_set volume interior_subset))
  filter_upwards [hforward,hinverse,ae_restrict_mem isOpen_interior.measurableSet]
    with x hxF hxG hx
  have hpi := hInterior hx
  have hFpi : T.forward (T.inverse x) ∈ interior T.cell := by
    rwa [T.rightInverse (interior_subset hx)]
  have hG : DifferentiableAt ℝ T.inverse (T.forward (T.inverse x)) := by
    rw [T.rightInverse (interior_subset hx)]
    exact hxG hx
  simpa only [T.rightInverse (interior_subset hx)] using
    inverse_derivative_of_differentiable T hL hpi hFpi (hxF hpi) hG

/-- A null reference frontier suffices for the same AE gate. No
pointwise claim that inverse images of all physical interior points are
reference-interior points is needed. -/
theorem closedCell_ae_inverse_derivative_of_frontier_null (T : MappedCell d)
    {L : ℝ} (hL : ClosedCellBiLipschitz T L)
    (hFrontier : volume (frontier T.refCell)=0) :
    ∀ᵐ x ∂volume.restrict (interior T.cell),
      ∃ A : E d ≃L[ℝ] E d,
        HasFDerivAt T.forward A.toContinuousLinearMap (T.inverse x) ∧
        HasFDerivAt T.inverse A.symm.toContinuousLinearMap x ∧
        ‖A.toContinuousLinearMap‖ ≤ L ∧ ‖A.symm.toContinuousLinearMap‖ ≤ L := by
  have hRef : ∀ᵐ p ∂volume.restrict T.refCell, p ∈ interior T.refCell := by
    apply (ae_restrict_iff' (chart_ref_compact T).measurableSet).mpr
    apply ae_iff.mpr
    apply measure_mono_null _ hFrontier
    intro p hp
    rw [frontier,(chart_ref_compact T).isClosed.closure_eq]
    have hpr : p ∈ T.refCell := by
      by_contra hpr
      exact hp (fun h => False.elim (hpr h))
    exact ⟨hpr,fun hpi => hp (fun _ => hpi)⟩
  have hInterior := (closedCell_ae_inverse T hL hRef).filter_mono
    (ae_mono (Measure.restrict_mono_set volume interior_subset))
  have hforward := (closedCell_ae_inverse T hL
    (closedCell_ae_forward_differentiable T hL)).filter_mono
      (ae_mono (Measure.restrict_mono_set volume interior_subset))
  have hinverse := (closedCell_ae_inverse_differentiable T hL).filter_mono
    (ae_mono (Measure.restrict_mono_set volume interior_subset))
  filter_upwards [hInterior,hforward,hinverse,
    ae_restrict_mem isOpen_interior.measurableSet] with x hpi hxF hxG hx
  have hFpi : T.forward (T.inverse x) ∈ interior T.cell := by
    rwa [T.rightInverse (interior_subset hx)]
  have hG : DifferentiableAt ℝ T.inverse (T.forward (T.inverse x)) := by
    rw [T.rightInverse (interior_subset hx)]
    exact hxG hx
  simpa only [T.rightInverse (interior_subset hx)] using
    inverse_derivative_of_differentiable T hL hpi hFpi (hxF hpi) hG

/-- The actual simplex reference geometry provides the null frontier.
This is applicable to every original full-dimensional mapped cell. -/
theorem closedCell_ae_inverse_derivative_of_convex (T : MappedCell d)
    {L : ℝ} (hL : ClosedCellBiLipschitz T L) (hConvex : Convex ℝ T.refCell) :
    ∀ᵐ x ∂volume.restrict (interior T.cell),
      ∃ A : E d ≃L[ℝ] E d,
        HasFDerivAt T.forward A.toContinuousLinearMap (T.inverse x) ∧
        HasFDerivAt T.inverse A.symm.toContinuousLinearMap x ∧
        ‖A.toContinuousLinearMap‖ ≤ L ∧ ‖A.symm.toContinuousLinearMap‖ ≤ L :=
  closedCell_ae_inverse_derivative_of_frontier_null T hL (hConvex.addHaar_frontier volume)

/-- The same actual derivative has a uniform lower norm estimate; no
matrix-average inverse is involved. -/
theorem derivative_lower_bound (A : E d ≃L[ℝ] E d) {L : ℝ}
    (hL : 0 < L) (hA : ‖A.symm.toContinuousLinearMap‖ ≤ L) (v : E d) :
    ‖v‖ / L ≤ ‖A v‖ := by
  apply (div_le_iff₀ hL).mpr
  have h := A.symm.toContinuousLinearMap.le_opNorm (A v)
  change ‖A.symm (A v)‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A v‖ at h
  rw [A.symm_apply_apply] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq (mul_comm _ _))

end RitzPk.Completion.Geometry.Host
