import RitzMain.Realization.PerturbedGraphCoordinates
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The actual compact C2 chart convention supplies locally Lipschitz graph
heights. Recenter a graph at any nearby boundary point with the same axis. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology InnerProductSpace
open scoped NNReal

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E} {z : E}

theorem HasOneSidedC2Boundary.exists_lipschitz_boundaryGraph (hΩ : HasOneSidedC2Boundary Ω)
    (hz : z ∈ frontier Ω) :
    ∃ (G : BoundaryGraph Ω z) (M : ℝ≥0), LipschitzWith M G.height := by
  obtain ⟨G, hC2⟩ := hΩ z hz
  have hzero : (0 : E) ∈ ball 0 G.radius := mem_ball_self G.radius_pos
  have hAt : ContDiffAt ℝ 1 G.height 0 :=
    (hC2.contDiffAt (isOpen_ball.mem_nhds hzero)).of_le (by norm_num)
  obtain ⟨M, U, hU, hL⟩ := hAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨f, hf, heq⟩ := hL.extend_real
  let R := min r G.radius
  have hR : 0 < R := lt_min hr G.radius_pos
  let H : BoundaryGraph Ω z :=
    { radius := R
      radius_pos := hR
      axis := G.axis
      axis_unit := G.axis_unit
      height := f
      height_zero := (heq (hBall (mem_ball_self hr))).symm.trans G.height_zero
      height_continuous := hf.continuous.continuousAt
      mem_iff := by
        intro x hx
        have hzeroBall : x - z ∈ ball (0 : E) R := by
          simpa only [mem_ball, dist_eq_norm, sub_zero] using hx
        have ht : tangentPart G.axis (x - z) ∈ ball (0 : E) R :=
          tangentPart_mem_ball G.axis_unit hzeroBall
        rw [← heq (hBall ((ball_subset_ball (min_le_left _ _)) ht))]
        exact G.mem_iff x ((ball_subset_ball (min_le_right _ _)) hx) }
  exact ⟨H, M, hf⟩

/-- The boundary in a Lipschitz chart is precisely its graph. -/
theorem BoundaryGraph.frontier_iff_eq (G : BoundaryGraph Ω z) (hΩ : IsOpen Ω)
    {M : ℝ≥0} (hG : LipschitzWith M G.height) {x : E} (hx : x ∈ ball z G.radius) :
    x ∈ frontier Ω ↔ inner ℝ G.axis (x - z) = G.height (tangentPart G.axis (x - z)) := by
  let n := G.axis
  let hn : ‖n‖ = 1 := G.axis_unit
  let φ (y : E) := inner ℝ n (y - z) - G.height (tangentPart n (y - z))
  have hφ : Continuous φ :=
    (continuous_const.inner (continuous_id.sub continuous_const)).sub
      (hG.continuous.comp ((tangentPart_continuous n).comp (continuous_id.sub continuous_const)))
  have hMem (y : E) (hy : y ∈ ball z G.radius) : y ∈ Ω ↔ φ y < 0 :=
    (G.mem_iff y hy).trans sub_neg.symm
  rw [← sub_eq_zero]
  change x ∈ frontier Ω ↔ φ x = 0
  constructor
  · intro hxf
    rw [hΩ.frontier_eq] at hxf
    have hnneg : 0 ≤ φ x := le_of_not_gt (fun h => hxf.2 ((hMem x hx).mpr h))
    apply le_antisymm _ hnneg
    by_contra hnpos
    have hpos : 0 < φ x := lt_of_not_ge hnpos
    have he : ∀ᶠ y in 𝓝 x, 0 < φ y := hφ.continuousAt.eventually (Ioi_mem_nhds hpos)
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball z G.radius := isOpen_ball.mem_nhds hx
    have hfreq : ∃ᶠ y in 𝓝 x, y ∈ Ω := mem_closure_iff_frequently.mp hxf.1
    obtain ⟨y, hyΩ, hypos, hyball⟩ := (hfreq.and_eventually (he.and hb)).exists
    exact (not_lt_of_gt hypos) ((hMem y hyball).mp hyΩ)
  · intro hφx
    rw [hΩ.frontier_eq]
    refine ⟨Metric.mem_closure_iff.mpr ?_, ?_⟩
    · intro ε hε
      have hx' : dist x z < G.radius := hx
      let a := min (ε / 2) ((G.radius - dist x z) / 2)
      have ha : 0 < a := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx'))
      let y := x - a • n
      have hxy : x - y = a • n := by dsimp only [y]; abel
      have hdist : dist x y = a := by
        rw [dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hn, mul_one]
      have hyball : y ∈ ball z G.radius := by
        rw [mem_ball]
        have htri := dist_triangle y x z
        rw [dist_comm y x, hdist] at htri
        have ha' : a ≤ (G.radius - dist x z) / 2 := min_le_right _ _
        linarith
      have hyz : y - z = (x - z) - a • n := by dsimp only [y]; abel
      have hpart : tangentPart n (y - z) = tangentPart n (x - z) := by
        rw [← tangentProjection_coe n hn, ← tangentProjection_coe n hn]
        rw [hyz, map_sub, map_smul, tangentProjection_axis, smul_zero, sub_zero]
      have hnormal : inner ℝ n (y - z) = inner ℝ n (x - z) - a := by
        simp [hyz, inner_sub_right, inner_smul_right, hn]
      have hφy : φ y = φ x - a := by
        dsimp only [φ]
        rw [hpart, hnormal]
        ring
      refine ⟨y, (hMem y hyball).mpr ?_, ?_⟩
      · rw [hφy, hφx]
        linarith
      · rw [hdist]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · intro h
      have hn' := (hMem x hx).mp h
      rw [hφx] at hn'
      exact (lt_irrefl 0) hn'

/-- A whole smaller chart is centered at a nearby boundary point, with the
same Lipschitz constant and axis. -/
theorem BoundaryGraph.exists_lipschitz_recentered (G : BoundaryGraph Ω z)
    (hΩ : IsOpen Ω) {M : ℝ≥0} (hG : LipschitzWith M G.height) {w : E}
    (hwf : w ∈ frontier Ω) (hw : w ∈ ball z (G.radius / 2)) :
    ∃ H : BoundaryGraph Ω w, H.axis = G.axis ∧ H.radius = G.radius / 2 ∧
      LipschitzWith M H.height := by
  let n := G.axis
  let hn : ‖n‖ = 1 := G.axis_unit
  let u := tangentPart n (w - z)
  let f (v : E) := G.height (v + u) - G.height u
  have hf : LipschitzWith M f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    dsimp only [f]
    rw [sub_sub_sub_cancel_right]
    simpa only [add_sub_add_right_eq_sub] using hG.norm_sub_le (x + u) (y + u)
  have hw' : w ∈ ball z G.radius := (ball_subset_ball (half_le_self G.radius_pos.le)) hw
  have hnormalw : inner ℝ n (w - z) = G.height u :=
    (G.frontier_iff_eq hΩ hG hw').mp hwf
  let H : BoundaryGraph Ω w :=
    { radius := G.radius / 2
      radius_pos := half_pos G.radius_pos
      axis := n
      axis_unit := hn
      height := f
      height_zero := by simp [f]
      height_continuous := hf.continuous.continuousAt
      mem_iff := by
        intro x hx
        have hx' : x ∈ ball z G.radius := by
          rw [mem_ball]
          have htri := dist_triangle x w z
          have h1 : dist x w < G.radius / 2 := hx
          have h2 : dist w z < G.radius / 2 := hw
          linarith
        have hcoord : x - z = (x - w) + (w - z) := by abel
        have ht : tangentPart n (x - z) = tangentPart n (x - w) + u := by
          change tangentPart n (x - z) = tangentPart n (x - w) + tangentPart n (w - z)
          rw [← tangentProjection_coe n hn, ← tangentProjection_coe n hn,
            ← tangentProjection_coe n hn, hcoord, map_add]
          rfl
        have hv : inner ℝ n (x - z) = inner ℝ n (x - w) + G.height u := by
          rw [hcoord, inner_add_right, hnormalw]
        refine (G.mem_iff x hx').trans ?_
        change inner ℝ n (x - z) < G.height (tangentPart n (x - z)) ↔
          inner ℝ n (x - w) < f (tangentPart n (x - w))
        rw [hv, ht]
        dsimp only [f]
        rw [lt_sub_iff_add_lt] }
  exact ⟨H, rfl, rfl, hf⟩

end RitzMain.Geometry
