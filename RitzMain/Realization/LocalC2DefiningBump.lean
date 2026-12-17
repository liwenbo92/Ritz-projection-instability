import RitzMain.Geometry.BoundaryNormal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A compactly supported smooth cutoff times the actual intrinsic chart
defining function. Its signs and its normal derivative are checked against
the original open domain and its geometric outward normal. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology InnerProductSpace

namespace RitzMain.Geometry
namespace IntrinsicC2BoundaryGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {z : E}

omit [FiniteDimensional ℝ E] in
theorem definingFunction_sub_axis (G : IntrinsicC2BoundaryGraph Ω z) (x : E) (a : ℝ) :
    G.definingFunction (x - a • G.axis) = G.definingFunction x - a := by
  have haxis : tangentProjection G.axis G.axis_unit G.axis = 0 := by
    apply Subtype.ext
    simpa only [tangentProjection_coe, ZeroMemClass.coe_zero, one_smul] using
      tangentPart_smul_self G.axis_unit (1 : ℝ)
  have hvec : (x - a • G.axis) - z = (x - z) - a • G.axis := by abel
  simp only [definingFunction, hvec, map_sub, map_smul, haxis, smul_zero, sub_zero,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, G.axis_unit, one_pow, mul_one]
  ring

theorem definingFunction_eq_zero_iff_frontier (G : IntrinsicC2BoundaryGraph Ω z)
    (hΩ : IsOpen Ω) {x : E} (hx : x ∈ ball z G.radius) :
    G.definingFunction x = 0 ↔ x ∈ frontier Ω := by
  constructor
  · intro hzero
    have hnot : x ∉ Ω := by
      intro hmem
      have h := (G.mem_iff_definingFunction_neg hx).mp hmem
      rw [hzero] at h
      exact lt_irrefl _ h
    rw [hΩ.frontier_eq]
    refine ⟨Metric.mem_closure_iff.mpr ?_, hnot⟩
    intro ε hε
    have hx' : dist x z < G.radius := hx
    let a := min (ε / 2) ((G.radius - dist x z) / 2)
    have ha : 0 < a := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx'))
    let y := x - a • G.axis
    have hxy : x - y = a • G.axis := by dsimp only [y]; abel
    have hdist : dist x y = a := by
      rw [dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs, abs_of_pos ha, G.axis_unit, mul_one]
    have hy : y ∈ ball z G.radius := by
      rw [mem_ball]
      have hTri := dist_triangle y x z
      rw [dist_comm y x, hdist] at hTri
      have hA : a ≤ (G.radius - dist x z) / 2 := min_le_right _ _
      linarith
    refine ⟨y, (G.mem_iff_definingFunction_neg hy).mpr ?_, ?_⟩
    · change G.definingFunction (x - a • G.axis) < 0
      rw [G.definingFunction_sub_axis, hzero]
      linarith
    · rw [hdist]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · exact fun h => G.definingFunction_zero_on_frontier hΩ h hx

theorem definingFunction_pos_iff_not_mem_closure (G : IntrinsicC2BoundaryGraph Ω z)
    (hΩ : IsOpen Ω) {x : E} (hx : x ∈ ball z G.radius) :
    0 < G.definingFunction x ↔ x ∉ closure Ω := by
  rw [closure_eq_self_union_frontier, mem_union, G.mem_iff_definingFunction_neg hx,
    ← G.definingFunction_eq_zero_iff_frontier hΩ hx]
  constructor
  · intro h hp
    exact hp.elim (not_lt_of_ge h.le) (ne_of_gt h)
  · intro h
    by_contra! hn
    exact h (lt_or_eq_of_le hn)

def definingPlateau (G : IntrinsicC2BoundaryGraph Ω z) : ContDiffBump z :=
  ⟨G.radius / 4, G.radius / 2, by linarith [G.radius_pos], by linarith [G.radius_pos]⟩

def cutoffDefiningFunction (G : IntrinsicC2BoundaryGraph Ω z) (x : E) : ℝ :=
  G.definingPlateau x * G.definingFunction x

omit [FiniteDimensional ℝ E] in
theorem cutoffDefiningFunction_eventually_zero (G : IntrinsicC2BoundaryGraph Ω z)
    {x : E} (hx : x ∉ ball z G.radius) :
    G.cutoffDefiningFunction =ᶠ[𝓝 x] (fun _ => 0) := by
  have hx' : x ∉ closedBall z (G.radius / 2) :=
    fun h => hx (closedBall_subset_ball (half_lt_self G.radius_pos) h)
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
  have hdist : G.radius / 2 < dist y z := by
    change ¬ dist y z ≤ G.radius / 2 at hy
    exact lt_of_not_ge hy
  have hzero : G.definingPlateau y = 0 := G.definingPlateau.zero_of_le_dist hdist.le
  simp only [cutoffDefiningFunction, hzero, zero_mul]

theorem cutoffDefiningFunction_contDiff (G : IntrinsicC2BoundaryGraph Ω z) :
    ContDiff ℝ 2 G.cutoffDefiningFunction := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ ball z G.radius
  · exact G.definingPlateau.contDiffAt.mul
      (G.definingFunction_contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx))
  · exact contDiffAt_const.congr_of_eventuallyEq (G.cutoffDefiningFunction_eventually_zero hx)

theorem cutoffDefiningFunction_hasCompactSupport (G : IntrinsicC2BoundaryGraph Ω z) :
    HasCompactSupport G.cutoffDefiningFunction :=
  G.definingPlateau.hasCompactSupport.mul_right

omit [FiniteDimensional ℝ E] in
theorem definingPlateau_one (G : IntrinsicC2BoundaryGraph Ω z) {x : E}
    (hx : x ∈ ball z (G.radius / 4)) : G.definingPlateau x = 1 :=
  G.definingPlateau.one_of_mem_closedBall (ball_subset_closedBall hx)

theorem cutoffDefiningFunction_signs (G : IntrinsicC2BoundaryGraph Ω z) (hΩ : IsOpen Ω)
    (x : E) :
    (x ∈ Ω → G.cutoffDefiningFunction x ≤ 0) ∧
    (x ∈ frontier Ω → G.cutoffDefiningFunction x = 0) ∧
    (x ∉ closure Ω → 0 ≤ G.cutoffDefiningFunction x) := by
  by_cases hx : x ∈ ball z G.radius
  · refine ⟨?_, ?_, ?_⟩
    · intro hi
      exact mul_nonpos_of_nonneg_of_nonpos G.definingPlateau.nonneg
        ((G.mem_iff_definingFunction_neg hx).mp hi).le
    · intro hf
      simp only [cutoffDefiningFunction, G.definingFunction_zero_on_frontier hΩ hf hx, mul_zero]
    · intro he
      exact mul_nonneg G.definingPlateau.nonneg
        ((G.definingFunction_pos_iff_not_mem_closure hΩ hx).mpr he).le
  · have heq := (G.cutoffDefiningFunction_eventually_zero hx).eq_of_nhds
    rw [heq]
    exact ⟨fun _ => le_rfl, fun _ => rfl, fun _ => le_rfl⟩

/-- On the frontier the cutoff derivative term vanishes. The remaining term
has the chart gradient's positive magnitude in the actual outward direction. -/
theorem cutoffDefiningFunction_fderiv_normal_ge_plateau
    (G : IntrinsicC2BoundaryGraph Ω z) (h : HasOneSidedC2Boundary Ω)
    (hΩ : IsOpen Ω) {x : E} (hx : x ∈ frontier Ω) :
    G.definingPlateau x ≤ fderiv ℝ G.cutoffDefiningFunction x (h.unitNormal x) := by
  by_cases hBall : x ∈ ball z G.radius
  · have hφ := (G.definingFunction_hasFDerivAt hBall).differentiableAt.hasFDerivAt
    have hψ := (G.definingPlateau.contDiffAt (n := 1) (x := x)).differentiableAt one_ne_zero
    have hderiv := (hψ.hasFDerivAt.mul hφ).fderiv
    change fderiv ℝ G.cutoffDefiningFunction x =
      G.definingPlateau x • fderiv ℝ G.definingFunction x +
        G.definingFunction x • fderiv ℝ (G.definingPlateau : E → ℝ) x at hderiv
    rw [hderiv, G.definingFunction_zero_on_frontier hΩ hx hBall, zero_smul, add_zero,
      smul_apply, smul_eq_mul, h.unitNormal_eq_graphNormal hΩ G hx hBall,
      G.definingFunction_fderiv_graphNormal hBall]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (G.definingFunction_gradient_norm_ge_one hBall) G.definingPlateau.nonneg
  · have hdist : G.radius ≤ dist x z := le_of_not_gt hBall
    rw [(G.cutoffDefiningFunction_eventually_zero hBall).fderiv_eq,
      fderiv_const_apply, G.definingPlateau.zero_of_le_dist ((half_le_self G.radius_pos.le).trans hdist),
      zero_apply]

end IntrinsicC2BoundaryGraph
end RitzMain.Geometry
