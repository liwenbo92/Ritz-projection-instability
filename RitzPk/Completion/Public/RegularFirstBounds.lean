import RitzPk.Completion.Public.NormalizedData
import RitzPk.Completion.Geometry.FixedChartBounds
import RitzPk.Completion.Geometry.CellwiseDerivative
import RitzPk.Completion.Geometry.HostDerivativeGate
import RitzPk.Completion.Core.BMOEllipticity

/-!
# First derivatives and Jacobians of the actual closed-cell charts

The two extensions need only be inverse on the cell. Differentiate the
left inverse identity at interior reference points and pass to the
boundary there. All estimates use the physical diameter and the given
whole-cell metric constant.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical

open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry Set Metric Filter
open scoped Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The true derivative of the physical inverse agrees with the inverse
linear map of the chart even at the image of a reference vertex. -/
theorem inverse_at_forward (T : MappedCell d)
    (hdense : T.refCell ⊆ closure (interior T.refCell))
    (f : RegularCellExtension T 1) (g : InverseRegularCellExtension T 1)
    {x : E d} (hx : x ∈ T.refCell) (A : E d ≃L[ℝ] E d)
    (hA : fderiv ℝ T.forward x = A.toContinuousLinearMap) :
    fderiv ℝ T.inverse (T.forward x) = A.symm.toContinuousLinearMap := by
  have hf : ContinuousOn (fderiv ℝ T.forward) T.refCell :=
    (f.regular.continuousOn_fderiv_of_isOpen f.neighborhood_open (by simp)).mono f.contains
  have hg : ContinuousOn (fderiv ℝ T.inverse) T.cell :=
    (g.regular.continuousOn_fderiv_of_isOpen g.neighborhood_open (by simp)).mono g.contains
  haveI : (𝓝[interior T.refCell] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hdense hx)
  have hcomp (v : E d) :
      fderiv ℝ T.inverse (T.forward x) (fderiv ℝ T.forward x v) = v := by
    let P := fun y => fderiv ℝ T.inverse (T.forward y) (fderiv ℝ T.forward y v)
    have hv : ContinuousOn (fun y => fderiv ℝ T.forward y v) T.refCell :=
      hf.clm_apply continuousOn_const
    have hc : ContinuousOn P T.refCell :=
      (hg.comp T.forwardCont T.mapsForward).clm_apply hv
    have ht : Tendsto P (𝓝[interior T.refCell] x) (𝓝 (P x)) :=
      (hc x hx).mono interior_subset
    have he : P =ᶠ[𝓝[interior T.refCell] x] fun _ => v := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' := interior_subset hy
      have df : DifferentiableAt ℝ T.forward y :=
        (f.regular.contDiffAt (f.neighborhood_open.mem_nhds (f.contains hy'))).differentiableAt
          (by simp)
      have dg : DifferentiableAt ℝ T.inverse (T.forward y) :=
        (g.regular.contDiffAt (g.neighborhood_open.mem_nhds
          (g.contains (T.mapsForward hy')))).differentiableAt (by simp)
      have hid : HasFDerivAt (T.inverse ∘ T.forward) (ContinuousLinearMap.id ℝ (E d)) y :=
        (hasFDerivAt_id y).congr_of_eventuallyEq (Host.inverse_comp_forward_eventually T hy)
      have hu := (dg.hasFDerivAt.comp y df.hasFDerivAt).unique hid
      exact congrArg (fun B : E d →L[ℝ] E d => B v) hu
    exact tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds
  apply ContinuousLinearMap.ext
  intro v
  have hv := hcomp (A.symm v)
  rw [hA] at hv
  change fderiv ℝ T.inverse (T.forward x) (A (A.symm v)) = A.symm v at hv
  rw [A.apply_symm_apply] at hv
  exact hv

private theorem reference_dense (M : MappedMesh Ω) (i : Fin M.n) :
    (M.T i).refCell ⊆ closure (interior (M.T i).refCell) := by
  rw [← FixedChart.referenceBasis_hull]
  exact affineBasisHull_subset_closure_interior (FixedChart.referenceBasis M i)

/-- Both operator bounds with their separate scales. The lower metric
inequality is applied to the preimage of an arbitrary direction. -/
theorem first_operator_bounds (hd : 0 < d) (M : MappedMesh Ω) {L : ℝ}
    (h : M.MetricBounds L) (i : Fin M.n) (f : RegularCellExtension (M.T i) 1)
    {x : E d} (hx : x ∈ (M.T i).refCell) (A : E d ≃L[ℝ] E d)
    (hA : fderiv ℝ (M.T i).forward x = A.toContinuousLinearMap) :
    ‖A.toContinuousLinearMap‖ ≤ L * diam (M.T i).cell ∧
    ‖A.symm.toContinuousLinearMap‖ ≤ (diam (M.T i).cell / L)⁻¹ := by
  have hh := FixedChart.cell_diameter_pos hd M i
  have hc := reference_dense M i
  constructor
  · have hl : LipschitzOnWith ⟨L * diam (M.T i).cell,(mul_pos h.1 hh).le⟩
        (M.T i).forward (M.T i).refCell :=
      LipschitzOnWith.of_dist_le_mul fun a ha b hb => (h.2 i a ha b hb).2
    have hf : ContinuousOn (fderiv ℝ (M.T i).forward) (M.T i).refCell :=
      (f.regular.continuousOn_fderiv_of_isOpen f.neighborhood_open (by simp)).mono f.contains
    haveI : (𝓝[interior (M.T i).refCell] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hc hx)
    have ht : Tendsto (fun y => ‖fderiv ℝ (M.T i).forward y‖) (𝓝[interior (M.T i).refCell] x)
        (𝓝 ‖fderiv ℝ (M.T i).forward x‖) := (hf.norm x hx).mono interior_subset
    rw [← hA]
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hy) hl
  · have hp := div_pos hh h.1
    have hl : ∀ a ∈ (M.T i).refCell, ∀ b ∈ (M.T i).refCell,
        dist a b ≤ (diam (M.T i).cell / L)⁻¹ * dist ((M.T i).forward a) ((M.T i).forward b) := by
      intro a ha b hb
      rw [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
      exact (h.2 i a ha b hb).1
    apply A.symm.toContinuousLinearMap.opNorm_le_bound (inv_pos.mpr hp).le
    intro v
    have hv := CellwiseLift.lower_on_closed_cell hc f.neighborhood_open f.contains
      (f.regular.of_le (by simp)) hl hx (A.symm v)
    rw [hA] at hv
    change ‖A.symm v‖ ≤ (diam (M.T i).cell / L)⁻¹ * ‖A (A.symm v)‖ at hv
    rw [A.apply_symm_apply] at hv
    exact hv

/-- The order-one normalized bounds hold for an arbitrary sequence of
mapped meshes under a common metric bound and two actual C¹ extensions. -/
def first_bounds (hd : 0 < d) (M : ℕ → MappedMesh Ω) (G : RegularGeometryConstants)
    (h : ∀ J, (M J).MetricBounds G.metric)
    (f : ∀ J i, RegularCellExtension ((M J).T i) 1)
    (g : ∀ J i, InverseRegularCellExtension ((M J).T i) 1)
    (hf : G.metric ≤ G.forward 1) (hg : G.metric ≤ G.inverse 1) :
    NormalizedRegularMaps M 1 G where
  forwardRegular := f
  inverseRegular := g
  metric := h
  jacobian := by
    intro J i x hx
    obtain ⟨A,hA⟩ := (f J i).nonsingular x hx
    obtain ⟨hu,hl⟩ := first_operator_bounds hd (M J) (h J) i (f J i) hx A hA
    have hh := FixedChart.cell_diameter_pos hd (M J) i
    rw [hA]
    exact BMO.det_bounds A (div_pos hh G.metric_pos) (mul_pos G.metric_pos hh) hu hl
  forwardBound := by
    intro r h₁ h₂ J i x hx
    have hr : r = 1 := le_antisymm h₂ h₁
    subst r
    obtain ⟨A,hA⟩ := (f J i).nonsingular x hx
    rw [norm_iteratedFDeriv_one, hA, pow_one]
    exact (first_operator_bounds hd (M J) (h J) i (f J i) hx A hA).1.trans
      (mul_le_mul_of_nonneg_right hf diam_nonneg)
  inverseBound := by
    intro r h₁ h₂ J i y hy
    have hr : r = 1 := le_antisymm h₂ h₁
    subst r
    have hx := ((M J).T i).mapsInverse hy
    obtain ⟨A,hA⟩ := (f J i).nonsingular _ hx
    have he := inverse_at_forward _ (reference_dense (M J) i) (f J i) (g J i) hx A hA
    rw [((M J).T i).rightInverse hy] at he
    have hh := FixedChart.cell_diameter_pos hd (M J) i
    have hb := (first_operator_bounds hd (M J) (h J) i (f J i) hx A hA).2
    rw [norm_iteratedFDeriv_one, he, Nat.cast_one, Real.rpow_neg hh.le, Real.rpow_one]
    rw [inv_div, div_eq_mul_inv] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hg (inv_pos.mpr hh).le)

end RitzPk.Completion.Public.RegularPhysical
