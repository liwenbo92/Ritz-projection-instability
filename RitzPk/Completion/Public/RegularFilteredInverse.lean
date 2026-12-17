import RitzPk.Completion.Public.RegularFilteredDilation
import RitzPk.Completion.Public.RegularFilteredReciprocal
import RitzPk.Completion.Public.RegularFilteredForward
import RitzPk.Completion.Public.PolynomialInverseRates

/-!
# Higher derivatives of the inverse on the same moving family

Rescale the physical input about an interior point by the diameter h of
that one cell. The derivative of the rescaled inverse is the reciprocal
of the normalized forward derivative along that inverse. The induction
only needs positive-order bounds on the inner map. Consequently no
bound on the location of the reference cell enters the constants.
Continuity of the original inverse derivatives gives the boundary values.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev Set Filter Metric
open RitzPk.Completion.Geometry FilteredLift
open scoped Topology Classical

variable {d m n : ℕ} {Ω : TopologicalSpace.Opens (E d)} {G : RegularGeometryConstants}

namespace InverseScale

def chart (T : MappedCell d) (y z : E d) := T.inverse (y + diam T.cell • z)

def matrix (T : MappedCell d) (x : E d) :=
  (diam T.cell)⁻¹ • fderiv ℝ T.forward x

theorem chart_zero (T : MappedCell d) (y : E d) :
    chart T y 0 = T.inverse y := by simp [chart]

theorem chart_smooth {T : MappedCell d} (g : InverseRegularCellExtension T m)
    {y : E d} (hy : y ∈ T.cell) (hn : n ≤ m) : ContDiffAt ℝ n (chart T y) 0 := by
  have hf : ContDiff ℝ n (fun z : E d => y + diam T.cell • z) :=
    by fun_prop
  have hg : ContDiffAt ℝ n T.inverse (y + diam T.cell • (0 : E d)) := by
    rw [smul_zero,add_zero]
    exact (g.regular.contDiffAt (g.neighborhood_open.mem_nhds (g.contains hy))).of_le
      (by exact_mod_cast hn)
  exact hg.comp 0 hf.contDiffAt

theorem matrix_bounds (hd : 0 < d) (M : MappedMesh Ω) {L : ℝ}
    (h : M.MetricBounds L) (i : Fin M.n) (f : RegularCellExtension (M.T i) 1)
    {x : E d} (hx : x ∈ (M.T i).refCell) :
    ‖matrix (M.T i) x‖ ≤ L ∧ ∀ v, ‖v‖ ≤ L * ‖matrix (M.T i) x v‖ := by
  obtain ⟨A,hA⟩ := f.nonsingular x hx
  obtain ⟨hu,hl⟩ := first_operator_bounds hd M h i f hx A hA
  have hh := FixedChart.cell_diameter_pos hd M i
  unfold matrix
  rw [hA]
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),← div_eq_inv_mul]
    exact (div_le_iff₀ hh).mpr hu
  intro v
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hh),← mul_assoc,← div_eq_mul_inv,← inv_div]
  have hv := A.symm.toContinuousLinearMap.le_opNorm (A v)
  change ‖A.symm (A v)‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A v‖ at hv
  rw [A.symm_apply_apply] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

/-- Equality of germs is used only at interior points. No extension
identity off the physical cell is assumed. -/
theorem derivative (hd : 0 < d) (M : MappedMesh Ω) (i : Fin M.n)
    (f : RegularCellExtension (M.T i) 1) (g : InverseRegularCellExtension (M.T i) 1)
    {y : E d} (hy : y ∈ interior (M.T i).cell) :
    fderiv ℝ (chart (M.T i) y) =ᶠ[𝓝 0]
      Ring.inverse ∘ (matrix (M.T i) ∘ chart (M.T i) y) := by
  let T := M.T i
  let h := diam T.cell
  have hh : 0 < h := FixedChart.cell_diameter_pos hd M i
  let p := fun z : E d => y + h • z
  have hp (z : E d) : HasFDerivAt p (h • ContinuousLinearMap.id ℝ (E d)) z :=
    ((hasFDerivAt_id z).const_smul h).const_add y
  have ht : Tendsto p (𝓝 0) (𝓝 y) := by
    have hu : Tendsto p (𝓝 0) (𝓝 (p 0)) := (hp 0).continuousAt
    simpa only [p,smul_zero,add_zero] using hu
  have he : ∀ᶠ w in 𝓝 y, w ∈ T.cell := mem_interior_iff_mem_nhds.mp hy
  filter_upwards [ht.eventually he] with z hz
  have hx := T.mapsInverse hz
  obtain ⟨A,hA⟩ := f.nonsingular _ hx
  have hD := inverse_at_forward T (FixedHost.referenceOpen_closure M i).symm.subset f g hx A hA
  rw [T.rightInverse hz] at hD
  have hg : DifferentiableAt ℝ T.inverse (p z) :=
    (g.regular.contDiffAt (g.neighborhood_open.mem_nhds (g.contains hz))).differentiableAt
      (by simp)
  change fderiv ℝ (T.inverse ∘ p) z = Ring.inverse (h⁻¹ • fderiv ℝ T.forward (T.inverse (p z)))
  rw [(hg.hasFDerivAt.comp z (hp z)).fderiv,hD,hA]
  have hcomp : (h⁻¹ • A.toContinuousLinearMap).comp
      (A.symm.toContinuousLinearMap.comp (h • ContinuousLinearMap.id ℝ (E d))) =
      (1 : ℝ) • ContinuousLinearMap.id ℝ (E d) := by
    rw [one_smul]
    apply ContinuousLinearMap.ext
    intro v
    change h⁻¹ • A (A.symm (h • v)) = v
    rw [A.apply_symm_apply,inv_smul_smul₀ hh.ne']
  simpa only [one_smul] using PolynomialHistory.NodalImage.Rate.right_linear zero_lt_one hcomp

set_option maxHeartbeats 1800000 in
theorem chart_tail (hd : 0 < d) (G : RegularGeometryConstants) (hn : n ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh Ω)
      (X : ForwardMaps M m G), (∀ j, (M j).maxDiameter ≤ 1) →
      ∀ j i y, y ∈ interior ((M j).T i).cell → JetTail n C (chart ((M j).T i) y) 0 := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro Ω M X _ j i y hy
    exact ⟨chart_smooth (X.inverseRegular j i) (interior_subset hy) hn,
      fun r hr hr' => by omega⟩
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih (by omega)
    obtain ⟨B,hB,hb⟩ := forward_ball (d := d) G (show n < m from hn)
    obtain ⟨K,hK,hk⟩ := inverse_ball d n G.metric G.metric_pos
    obtain ⟨P,hP,hp⟩ := comp_tail n (E d) (E d) (E d →L[ℝ] E d) A B hA.le hB.le
    obtain ⟨C,hC,hc⟩ := comp_ball n (E d) (E d →L[ℝ] E d) (E d →L[ℝ] E d) P K hP.le hK.le
    refine ⟨C,hC,?_⟩
    intro Ω M X hs j i y hy
    let T := (M j).T i
    let v := chart T y
    have hv : v 0 ∈ T.refCell := by
      rw [show v 0 = T.inverse y from chart_zero T y]
      exact T.mapsInverse (interior_subset hy)
    have hvn := ha M X hs j i y hy
    have hbn : JetBall n B (matrix T) (v 0) :=
      hb M X hs j i (FixedChart.cell_diameter_pos hd (M j) i) _ hv
    have hpn := hp v (matrix T) 0 hvn hbn
    have hmet := matrix_bounds hd (M j) (X.first.metric j) i (X.first.forwardRegular j i) hv
    have hkn := hk (matrix T (v 0)) hmet.1 hmet.2
    have hcn := hc (matrix T ∘ v) Ring.inverse 0 hpn hkn
    have he := derivative hd (M j) i (X.first.forwardRegular j i) (X.first.inverseRegular j i) hy
    exact JetTail.of_derivative (chart_smooth (X.inverseRegular j i) (interior_subset hy) hn)
      (hcn.congr he)

end InverseScale

/-- Choose the budget once for the entire order range. The physical
derivative is that of the actual ambient representative on the boundary.
The proof uses the derivative of order m, never of order m+1. -/
theorem inverse_package (hd : 0 < d) (hm : 1 ≤ m) (G : RegularGeometryConstants) :
    ∃ I : ℕ → ℝ, ∀ {Ω : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh Ω)
      (X : ForwardMaps M m G), (∀ j, (M j).maxDiameter ≤ 1) →
      ∀ r, 2 ≤ r → r ≤ m → ∀ j i x, x ∈ ((M j).T i).cell →
        ‖iteratedFDeriv ℝ r ((M j).T i).inverse x‖ ≤
          I r * diam ((M j).T i).cell ^ (-(r : ℝ)) := by
  obtain ⟨C,_,hc⟩ := InverseScale.chart_tail hd G (le_refl m)
  refine ⟨fun _ => C,?_⟩
  intro Ω M X hs r hr hrm j i x hx
  let T := (M j).T i
  let g := X.inverseRegular j i
  have hw : ContinuousOn (iteratedFDerivWithin ℝ r T.inverse g.neighborhood) g.neighborhood :=
    g.regular.continuousOn_iteratedFDerivWithin (by exact_mod_cast hrm)
      g.neighborhood_open.uniqueDiffOn
  have hg : ContinuousOn (iteratedFDeriv ℝ r T.inverse) g.neighborhood :=
    hw.congr (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := T.inverse) r g.neighborhood_open).symm
  haveI : (𝓝[interior T.cell] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (physical_dense (M j) i (X.first.forwardRegular j i) hx)
  have ht : Tendsto (fun y => ‖iteratedFDeriv ℝ r T.inverse y‖) (𝓝[interior T.cell] x)
      (𝓝 ‖iteratedFDeriv ℝ r T.inverse x‖) := (hg.norm x (g.contains hx)).mono
        (interior_subset.trans g.contains)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact undilate T.inverse y (FixedChart.cell_diameter_pos hd (M j) i)
    ((hc M X hs j i y hy).2 r (by omega) hrm)

end RitzPk.Completion.Public.RegularPhysical
