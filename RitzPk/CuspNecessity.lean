import RitzPk.CellwisePresentation
import RitzPk.Completion.Geometry.FixedChartTopology
import RitzPk.Completion.Geometry.IntrinsicOpenImage
import RitzPk.Completion.Geometry.HostCoreClearance
import RitzPk.Completion.Public.ThicknessGauge

/-!
# A necessary thickness condition for finite mapped realizations

Only the finite cover, interior fit, and the individual closed-cell metric
bounds are used. In particular, this argument applies even without chart
agreement or boundary-fitted faces.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Metric Completion Completion.Public
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace Cusp

private theorem contracted_ball {S : Set (E d)} (hc : Convex ℝ S) {a x : E d}
    {ρ t : ℝ} (hx : x ∈ S) (hρ : closedBall a ρ ⊆ S) (ht : 0 < t) (ht' : t ≤ 1) :
    closedBall ((1 - t) • x + t • a) (t * ρ) ⊆ S := by
  intro z hz
  let b := (1 - t) • x + t • a
  let u := a + t⁻¹ • (z - b)
  have hu : u ∈ closedBall a ρ := by
    rw [mem_closedBall, dist_eq_norm]
    dsimp [u]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact (inv_mul_le_iff₀ ht).mpr (by rw [← dist_eq_norm]; exact hz)
  have h := hc hx (hρ hu) (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t)
  rwa [show (1 - t) • x + t • u = z from by
    dsimp [u]
    rw [smul_add, smul_inv_smul₀ ht.ne', ← add_assoc]
    exact add_sub_cancel _ _] at h

private theorem ball_in_cell (hd : 2 ≤ d) (M : MappedMesh Ω) (i : Fin M.n)
    {L : ℝ} (hL : ClosedCellBiLipschitz (M.T i) L) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ (M.T i).cell, ∀ r : ℝ, 0 < r → r < 1 →
      ∃ z : E d, ball z (c*r) ⊆ (Ω : Set (E d)) ∩ ball y r := by
  let T := M.T i
  have hconv : Convex ℝ T.refCell := by
    change Convex ℝ (M.T i).refCell
    rw [M.refSimplex]
    exact convex_convexHull _ _
  have hne := affineBasisHull_interior_nonempty (Geometry.FixedChart.referenceBasis M i)
  rw [Geometry.FixedChart.referenceBasis_hull] at hne
  obtain ⟨a,ha⟩ := hne
  obtain ⟨ρ,hρ,hB⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  let D := diam T.refCell
  let K := 1 + 2*L*D
  have hD : 0 ≤ D := diam_nonneg
  have hpos := hL.1
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let c := min (1/2) (ρ/K/(2*L))
  refine ⟨c, lt_min (by norm_num) (by positivity), ?_⟩
  intro y hy r hr hr'
  let x := T.inverse y
  have hx : x ∈ T.refCell := T.mapsInverse hy
  let t := r/K
  have ht : 0 < t := div_pos hr hK'
  have ht' : t ≤ 1 := (div_le_one hK').mpr (hr'.le.trans hK)
  let b := (1-t) • x + t • a
  have hb : closedBall b (t*ρ) ⊆ T.refCell := contracted_ball hconv hx hB ht ht'
  have hB' := Geometry.Host.image_closedBall_subset_interior T hL
    (Geometry.Intrinsic.maps_reference_interior hd T hL hconv) Subset.rfl
    (Geometry.Host.chart_ref_compact T) (mul_pos ht hρ) hb
  rw [Geometry.Host.chart_forward_image] at hB'
  have hdist : dist (T.forward b) y ≤ r/2 := by
    calc
      dist (T.forward b) y = dist (T.forward b) (T.forward x) := by
        rw [show T.forward x = y from T.rightInverse hy]
      _ ≤ L * dist b x := (hL.2 b (hb (mem_closedBall_self (mul_pos ht hρ).le)) x hx).2
      _ = L * (t * dist a x) := by
        rw [dist_eq_norm, show b - x = t • (a-x) from by
          dsimp [b]; rw [sub_smul, one_smul, smul_sub]; abel,
          norm_smul,Real.norm_eq_abs,abs_of_pos ht,← dist_eq_norm]
      _ ≤ L * (t*D) := by
        gcongr
        exact dist_le_diam_of_mem T.boundedRef (interior_subset ha) hx
      _ ≤ t * K / 2 := by unfold K; linarith
      _ = r / 2 := by rw [show t * K = r from div_mul_cancel₀ r hK'.ne']
  refine ⟨T.forward b, ?_⟩
  intro w hw
  have hw' := mem_ball.mp hw
  constructor
  · apply M.interiorsFit i
    apply hB'
    rw [mem_closedBall]
    calc
      _ ≤ c*r := hw'.le
      _ ≤ ρ/K/(2*L)*r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
      _ = t*ρ/(2*L) := by unfold t; ring
  · rw [mem_ball]
    have hw'' : c*r ≤ 1/2*r := mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
    exact (dist_triangle w (T.forward b) y).trans_lt (by linarith)

end Cusp

/-- Closed-cell bi-Lipschitz bounds, even cell-dependent ones, force
a uniform interior ball at every sufficiently small boundary scale. -/
theorem MappedMesh.interiorCorkscrews (M : MappedMesh Ω) (hd : 2 ≤ d)
    (h : ∀ i, ∃ L, ClosedCellBiLipschitz (M.T i) L) : UniformInteriorCorkscrews Ω := by
  choose c hc hball using fun i => Cusp.ball_in_cell hd M i (h i).choose_spec
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ c
    ⟨⟨0,M.nPos⟩,Finset.mem_univ _⟩
  refine ⟨c i,1,hc i,zero_lt_one,?_⟩
  intro y hy r hr hr'
  have hy' := frontier_subset_closure hy
  rw [M.cover] at hy'
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy'
  obtain ⟨z,hz⟩ := hball j y hj r hr hr'
  exact ⟨z,(ball_subset_ball (mul_le_mul_of_nonneg_right
    (hi j (Finset.mem_univ _)) hr.le)).trans hz⟩

theorem Completion.FixedRealization.interiorCorkscrews
    (R : FixedRealization Ω) (hd : 2 ≤ d) : UniformInteriorCorkscrews Ω :=
  R.mesh.interiorCorkscrews hd fun i => ⟨_,R.chartBiLipschitz i⟩

theorem CellwisePresentation.interiorCorkscrews {m : ℕ}
    (P : CellwisePresentation Ω m) (hd : 2 ≤ d) : UniformInteriorCorkscrews Ω :=
  P.initial.interiorCorkscrews hd

end RitzPk
