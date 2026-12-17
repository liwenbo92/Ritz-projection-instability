import RitzMain.Geometry.OneSidedDomain
import RitzMain.Geometry.Coorientation
import RitzMain.Geometry.BoundedExtension
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
Actual defining functions and outward normal directions from one-sided C2 graphs.
The final smooth-mesh theorem will construct its normal field from these charts;
no tubular neighborhood or regular triangulation is assumed in this file.
-/

set_option autoImplicit false
open Set Metric Filter Topology InnerProductSpace
open scoped NNReal

namespace RitzMain.Geometry
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {z : E}

namespace IntrinsicC2BoundaryGraph

def definingFunction (G : IntrinsicC2BoundaryGraph Ω z) (x : E) : ℝ :=
  inner ℝ G.axis (x - z) - G.height (tangentProjection G.axis G.axis_unit (x - z))

theorem definingFunction_zero (G : IntrinsicC2BoundaryGraph Ω z) : G.definingFunction z = 0 := by
  simp [definingFunction, G.height_zero]

theorem mem_iff_definingFunction_neg (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z G.radius) : x ∈ Ω ↔ G.definingFunction x < 0 := by
  rw [G.mem_iff x hx]
  exact (sub_neg).symm

theorem projection_shift_mem (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z G.radius) :
    tangentProjection G.axis G.axis_unit (x - z) ∈
      ball (0 : tangentSubspace G.axis) G.radius := by
  rw [mem_ball, dist_zero_right]
  exact (tangentProjection_norm_le G.axis G.axis_unit _).trans_lt
    (by simpa only [mem_ball, dist_eq_norm] using hx)

theorem definingFunction_contDiffOn (G : IntrinsicC2BoundaryGraph Ω z) :
    ContDiffOn ℝ 2 G.definingFunction (ball z G.radius) := by
  have hlin : ContDiff ℝ 2 (fun x : E => inner ℝ G.axis (x - z)) :=
    (innerSL ℝ G.axis).contDiff.comp (contDiff_id.sub contDiff_const)
  have hp : ContDiff ℝ 2 (fun x : E => tangentProjection G.axis G.axis_unit (x - z)) :=
    (tangentProjection G.axis G.axis_unit).contDiff.comp (contDiff_id.sub contDiff_const)
  exact hlin.contDiffOn.sub (G.height_C2.comp hp.contDiffOn (fun _ hx => G.projection_shift_mem hx))

theorem definingFunction_hasFDerivAt (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z G.radius) :
    HasFDerivAt G.definingFunction
      (innerSL ℝ G.axis -
        (fderiv ℝ G.height (tangentProjection G.axis G.axis_unit (x - z))).comp
          (tangentProjection G.axis G.axis_unit)) x := by
  have hh := (G.height_C2.contDiffAt
    (isOpen_ball.mem_nhds (G.projection_shift_mem hx))).differentiableAt (by norm_num)
  have hp : HasFDerivAt (fun y : E => tangentProjection G.axis G.axis_unit (y - z))
      (tangentProjection G.axis G.axis_unit) x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using!
      (tangentProjection G.axis G.axis_unit).hasFDerivAt.comp x (hasFDerivAt_sub_const z)
  have ha : HasFDerivAt (fun y : E => inner ℝ G.axis (y - z)) (innerSL ℝ G.axis) x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, innerSL_apply_apply] using!
      (innerSL ℝ G.axis).hasFDerivAt.comp x (hasFDerivAt_sub_const z)
  exact ha.sub (hh.hasFDerivAt.comp (f := fun y : E =>
    tangentProjection G.axis G.axis_unit (y - z)) x hp)

theorem definingFunction_fderiv_axis (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z G.radius) : fderiv ℝ G.definingFunction x G.axis = 1 := by
  rw [(G.definingFunction_hasFDerivAt hx).fderiv]
  have hp0 : tangentProjection G.axis G.axis_unit G.axis = 0 := by
    apply Subtype.ext
    simpa only [tangentProjection_coe, ZeroMemClass.coe_zero, one_smul] using
      tangentPart_smul_self G.axis_unit (1 : ℝ)
  simp [hp0, innerSL_apply_apply, real_inner_self_eq_norm_sq, G.axis_unit]

theorem definingFunction_fderiv_ne_zero (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z G.radius) : fderiv ℝ G.definingFunction x ≠ 0 := by
  intro h
  have hval := G.definingFunction_fderiv_axis hx
  rw [h] at hval
  norm_num at hval

theorem definingFunction_gradient_norm_ge_one (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z G.radius) : 1 ≤ ‖gradient G.definingFunction x‖ := by
  have hid : inner ℝ (gradient G.definingFunction x) G.axis = 1 := by
    rw [inner_gradient_left]
    exact G.definingFunction_fderiv_axis hx
  have hbound := norm_inner_le_norm (𝕜 := ℝ) (gradient G.definingFunction x) G.axis
  simpa only [hid, norm_one, G.axis_unit, mul_one] using hbound

def graphNormal (G : IntrinsicC2BoundaryGraph Ω z) (x : E) : E :=
  NormedSpace.normalize (gradient G.definingFunction x)

theorem graphNormal_unit (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z G.radius) : ‖G.graphNormal x‖ = 1 := by
  apply NormedSpace.norm_normalize
  intro hg
  have h := G.definingFunction_gradient_norm_ge_one hx
  rw [hg, norm_zero] at h
  norm_num at h

theorem definingFunction_gradient_ne_zero (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z G.radius) : gradient G.definingFunction x ≠ 0 := by
  intro hzero
  have h := G.definingFunction_gradient_norm_ge_one hx
  rw [hzero, norm_zero] at h
  norm_num at h

theorem definingFunction_gradient_C1 (G : IntrinsicC2BoundaryGraph Ω z) :
    ContDiffOn ℝ 1 (gradient G.definingFunction) (ball z G.radius) := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ G.definingFunction) (ball z G.radius) :=
    G.definingFunction_contDiffOn.fderiv_of_isOpen isOpen_ball (by norm_num)
  exact (toDual ℝ E).symm.contDiff.comp_contDiffOn hd

theorem graphNormal_C1 (G : IntrinsicC2BoundaryGraph Ω z) :
    ContDiffOn ℝ 1 G.graphNormal (ball z G.radius) := by
  have hg := G.definingFunction_gradient_C1
  have hn : ContDiffOn ℝ 1 (fun x => ‖gradient G.definingFunction x‖)
      (ball z G.radius) := hg.norm ℝ (fun _ hx => G.definingFunction_gradient_ne_zero hx)
  exact (hn.inv (fun _ hx => norm_ne_zero_iff.mpr
    (G.definingFunction_gradient_ne_zero hx))).smul hg

theorem definingFunction_zero_on_frontier (G : IntrinsicC2BoundaryGraph Ω z)
    (hΩ : IsOpen Ω) {x : E} (hxf : x ∈ frontier Ω) (hx : x ∈ ball z G.radius) :
    G.definingFunction x = 0 := by
  have hnot : x ∉ Ω := by
    rw [hΩ.frontier_eq] at hxf
    exact hxf.2
  have hn : 0 ≤ G.definingFunction x :=
    le_of_not_gt (fun hneg => hnot ((G.mem_iff_definingFunction_neg hx).mpr hneg))
  apply le_antisymm _ hn
  by_contra hpos
  have hp : 0 < G.definingFunction x := lt_of_not_ge hpos
  have hc : ContinuousAt G.definingFunction x :=
    G.definingFunction_contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
  have he : ∀ᶠ y in 𝓝 x, 0 < G.definingFunction y := hc.eventually (Ioi_mem_nhds hp)
  have hb : ∀ᶠ y in 𝓝 x, y ∈ ball z G.radius := isOpen_ball.mem_nhds hx
  have hcl : x ∈ closure Ω := frontier_subset_closure hxf
  have hfreq : ∃ᶠ y in 𝓝 x, y ∈ Ω := mem_closure_iff_frequently.mp hcl
  obtain ⟨y, hyΩ, hypos, hyball⟩ := (hfreq.and_eventually (he.and hb)).exists
  exact (not_lt_of_gt hypos) ((G.mem_iff_definingFunction_neg hyball).mp hyΩ)

/-- The actual gradient represents the Fréchet derivative, in real physical
coordinates. -/
theorem definingFunction_hasFDerivAt_gradient (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z G.radius) :
    HasFDerivAt G.definingFunction (innerSL ℝ (gradient G.definingFunction x)) x := by
  have hdiff := (G.definingFunction_hasFDerivAt hx).differentiableAt
  have hid : innerSL ℝ (gradient G.definingFunction x) = fderiv ℝ G.definingFunction x := by
    ext v
    exact inner_gradient_left
  rw [hid]
  exact hdiff.hasFDerivAt

/-- Graph charts for the same open side give the same outward unit normal at
every boundary point in their overlap, even when their axes differ. -/
theorem graphNormal_eq_on_overlap {w : E}
    (G : IntrinsicC2BoundaryGraph Ω z) (H : IntrinsicC2BoundaryGraph Ω w)
    (hΩ : IsOpen Ω) {x : E} (hxf : x ∈ frontier Ω)
    (hxG : x ∈ ball z G.radius) (hxH : x ∈ ball w H.radius) :
    G.graphNormal x = H.graphNormal x := by
  apply normalized_gradient_eq_of_local_sublevel
    (G.definingFunction_hasFDerivAt_gradient hxG)
    (H.definingFunction_hasFDerivAt_gradient hxH)
    (G.definingFunction_zero_on_frontier hΩ hxf hxG)
    (H.definingFunction_zero_on_frontier hΩ hxf hxH)
    (G.definingFunction_gradient_ne_zero hxG)
    (H.definingFunction_gradient_ne_zero hxH)
  filter_upwards [isOpen_ball.mem_nhds hxG, isOpen_ball.mem_nhds hxH] with y hyG hyH hneg
  exact (H.mem_iff_definingFunction_neg hyH).mp
    ((G.mem_iff_definingFunction_neg hyG).mpr hneg)

theorem definingFunction_fderiv_graphNormal (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z G.radius) :
    fderiv ℝ G.definingFunction x (G.graphNormal x) = ‖gradient G.definingFunction x‖ := by
  rw [← inner_gradient_left]
  have hn : ‖gradient G.definingFunction x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (G.definingFunction_gradient_ne_zero hx)
  simp [graphNormal, NormedSpace.normalize, inner_smul_right,
    real_inner_self_eq_norm_sq, pow_two, hn]

/-- The chosen direction is actually outward: the opposite ray enters the
open domain for all sufficiently small positive times at each boundary point. -/
theorem graphNormal_inward_eventually (G : IntrinsicC2BoundaryGraph Ω z)
    (hΩ : IsOpen Ω) {x : E} (hxf : x ∈ frontier Ω) (hx : x ∈ ball z G.radius) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x - t • G.graphNormal x ∈ Ω := by
  have hn : 0 < ‖gradient G.definingFunction x‖ :=
    lt_of_lt_of_le zero_lt_one (G.definingFunction_gradient_norm_ge_one hx)
  have hslope : Tendsto
      (fun t : ℝ => t⁻¹ * (G.definingFunction (x + t • (-G.graphNormal x)) -
        G.definingFunction x)) (𝓝[>] 0) (𝓝 (-‖gradient G.definingFunction x‖)) := by
    simpa only [map_neg, G.definingFunction_fderiv_graphNormal hx] using
      directional_slope_tendsto (G.definingFunction_hasFDerivAt hx).differentiableAt.hasFDerivAt
        (-G.graphNormal x)
  have he := hslope.eventually (Iio_mem_nhds (neg_neg_of_pos hn))
  have hpath : Tendsto (fun t : ℝ => x + t • (-G.graphNormal x)) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x + t • (-G.graphNormal x)) 0 := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hb := hpath.eventually (isOpen_ball.mem_nhds hx)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [he, hb, ht] with t hneg hball hpos
  have hF : G.definingFunction (x + t • (-G.graphNormal x)) < 0 := by
    rw [G.definingFunction_zero_on_frontier hΩ hxf hx, sub_zero] at hneg
    by_contra hnot
    exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr hpos).le (le_of_not_gt hnot))) hneg
  have hin := (G.mem_iff_definingFunction_neg hball).mpr hF
  simpa only [smul_neg, sub_eq_add_neg] using hin

end IntrinsicC2BoundaryGraph

namespace HasOneSidedC2Boundary

/-- A chart chosen only from the domain's actual one-sided C2 graph property. -/
def chartAt (h : HasOneSidedC2Boundary Ω) (x : E) (hx : x ∈ frontier Ω) :
    IntrinsicC2BoundaryGraph Ω x :=
  Classical.choice (hasOneSidedC2Boundary_iff_intrinsic.mp h x hx)

/-- The geometric outward unit normal on the boundary, extended by zero as a
set function. This zero extension is not claimed continuous off the boundary. -/
def unitNormal (h : HasOneSidedC2Boundary Ω) (x : E) : E := by
  classical
  exact if hx : x ∈ frontier Ω then (h.chartAt x hx).graphNormal x else 0

theorem unitNormal_eq_graphNormal (h : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω)
    {x z : E} (G : IntrinsicC2BoundaryGraph Ω z) (hxf : x ∈ frontier Ω)
    (hxG : x ∈ ball z G.radius) : h.unitNormal x = G.graphNormal x := by
  rw [unitNormal, dif_pos hxf]
  apply IntrinsicC2BoundaryGraph.graphNormal_eq_on_overlap _ G hΩ hxf _ hxG
  exact mem_ball_self (h.chartAt x hxf).radius_pos

theorem unitNormal_unit (h : HasOneSidedC2Boundary Ω) {x : E} (hx : x ∈ frontier Ω) :
    ‖h.unitNormal x‖ = 1 := by
  rw [unitNormal, dif_pos hx]
  exact (h.chartAt x hx).graphNormal_unit (mem_ball_self (h.chartAt x hx).radius_pos)

theorem unitNormal_inward_eventually (h : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω)
    {x : E} (hx : x ∈ frontier Ω) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x - t • h.unitNormal x ∈ Ω := by
  rw [unitNormal, dif_pos hx]
  exact (h.chartAt x hx).graphNormal_inward_eventually hΩ hx
    (mem_ball_self (h.chartAt x hx).radius_pos)

theorem unitNormal_locallyLipschitzOn (h : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω) :
    LocallyLipschitzOn (frontier Ω) h.unitNormal := by
  intro x hx
  let G := h.chartAt x hx
  have hxG : x ∈ ball x G.radius := mem_ball_self G.radius_pos
  have hc : ContDiffAt ℝ 1 G.graphNormal x :=
    G.graphNormal_C1.contDiffAt (isOpen_ball.mem_nhds hxG)
  obtain ⟨K, t, ht, hKt⟩ := hc.exists_lipschitzOnWith
  let u := (t ∩ ball x G.radius) ∩ frontier Ω
  have hu : u ∈ 𝓝[frontier Ω] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem ht (isOpen_ball.mem_nhds hxG)))
      self_mem_nhdsWithin
  refine ⟨K, u, hu, ?_⟩
  intro y hy v hv
  rw [h.unitNormal_eq_graphNormal hΩ G hy.2 hy.1.2,
      h.unitNormal_eq_graphNormal hΩ G hv.2 hv.1.2]
  exact hKt hy.1.1 hv.1.1

theorem exists_unitNormal_lipschitzOn (h : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω)
    (hc : IsCompact (frontier Ω)) :
    ∃ K : ℝ≥0, LipschitzOnWith K h.unitNormal (frontier Ω) :=
  (h.unitNormal_locallyLipschitzOn hΩ).exists_lipschitzOnWith_of_compact hc

/-- The ambient field is constructed from the boundary charts. Its Lipschitz
constant and norm bound are finite and it has compact support. -/
theorem exists_ambient_normal_field (h : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω)
    (hc : IsCompact (frontier Ω)) :
    ∃ (W : E → E) (K M : ℝ≥0), EqOn W h.unitNormal (frontier Ω) ∧
      LipschitzWith K W ∧ (∀ x, ‖W x‖ ≤ (M : ℝ)) ∧ HasCompactSupport W ∧
      (∀ x ∈ frontier Ω, ‖W x‖ = 1) := by
  obtain ⟨L, hL⟩ := h.exists_unitNormal_lipschitzOn hΩ hc
  obtain ⟨C, _hC, hext⟩ := exists_compact_lipschitz_extension_constant (E := E)
  obtain ⟨W, hW, hn, hl, hs⟩ := hext (frontier Ω) hc.isBounded h.unitNormal L 1 hL
    (fun x hx => by simpa only [NNReal.coe_one, h.unitNormal_unit hx] using le_refl (1 : ℝ))
  refine ⟨W, C * (L + 1), C * 1, hW, hl, hn, hs, ?_⟩
  intro x hx
  rw [hW hx]
  exact h.unitNormal_unit hx

end HasOneSidedC2Boundary
end
end RitzMain.Geometry
