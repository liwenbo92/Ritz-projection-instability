import RitzMain.Realization.AdmissibleRitzBackground
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem interior_clearance_pos
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    {x : E d} (hx : x ∈ (Ω : Set (E d))) :
    0 < infDist x (frontier (Ω : Set (E d))) := by
  apply (isClosed_frontier.notMem_iff_infDist_pos hfront).mp
  exact fun h =>
    (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen)) h hx

/-- A compact set has one strictly positive clearance from the actual
frontier.  The compact set may be empty; no regular-open replacement of Ω
is used. -/
theorem compact_uniform_clearance
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (K : Set (E d)) (hK : IsCompact K) (hinside : K ⊆ (Ω : Set (E d))) :
    ∃ δ : ℝ, 0 < δ ∧ K ⊆ deepInterior (Ω : Set (E d)) δ := by
  obtain ⟨a, ha, hmin⟩ := hK.exists_forall_le'
    (continuous_infDist_pt (frontier (Ω : Set (E d)))).continuousOn
    (fun x hx => interior_clearance_pos hfront (hinside hx))
  refine ⟨a/2, half_pos ha, ?_⟩
  intro x hx
  exact ⟨hinside hx, (half_lt_self ha).trans_le (hmin x hx)⟩

/-- For all sufficiently small positive thresholds, the strict core is
nonempty.  This fact precedes every near-minimizer argument involving it. -/
theorem small_deepInterior_nonempty
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t < δ →
      (deepInterior (Ω : Set (E d)) t).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨infDist x (frontier (Ω : Set (E d))),
    interior_clearance_pos hfront hx, fun t ht => ⟨x, hx, ht⟩⟩

/-- An actual interior ball bounds the distance to the actual frontier.
This direction uses openness, not convexity or boundary charts. -/
theorem radius_le_clearance_of_ball_subset
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    {x : E d} {r : ℝ} (hball : ball x r ⊆ (Ω : Set (E d))) :
    r ≤ infDist x (frontier (Ω : Set (E d))) := by
  apply (le_infDist hfront).mpr
  intro y hy
  by_contra h
  have hyball : y ∈ ball x r := by
    simpa only [mem_ball, dist_comm] using lt_of_not_ge h
  exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen))
    hy (hball hyball)

/-- Every ball with radius below the actual interior clearance stays in Ω.
The complement-distance identity is taken from the existing Euclidean
frontier theorem; there is no assumption that Ω equals int(cl Ω). -/
theorem interior_frontier_infDist_eq_compl
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    {x : E d} (hx : x ∈ (Ω : Set (E d))) :
    infDist x (frontier (Ω : Set (E d))) = infDist x (Ω : Set (E d))ᶜ := by
  have hproper : (Ω : Set (E d)) ≠ univ := by
    intro h
    simpa [h] using hfront
  obtain ⟨z, hz, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hproper
  have hcompare : infDist x (frontier (Ω : Set (E d))) ≤
      infDist x (Ω : Set (E d))ᶜ := by
    rw [hdist]
    exact infDist_le_dist_of_mem hz
  refine le_antisymm hcompare ((le_infDist hfront).mpr ?_)
  intro y hy
  apply infDist_le_dist_of_mem
  exact fun hyΩ =>
    (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen)) hy hyΩ

theorem ball_subset_of_clearance
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    {x : E d} (hx : x ∈ (Ω : Set (E d))) {r : ℝ}
    (hr : r ≤ infDist x (frontier (Ω : Set (E d)))) :
    ball x r ⊆ (Ω : Set (E d)) := by
  rw [interior_frontier_infDist_eq_compl hfront hx] at hr
  exact (ball_subset_ball hr).trans ball_infDist_compl_subset

/-- A shrinking actual clearance allowance exhausts every compact subset
at all sufficiently late indices.  No monotonicity of the domains is needed. -/
theorem compact_exhaustion_of_clearance
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (D : ℕ → Set (E d)) (error : ℕ → ℝ)
    (herror : Tendsto error atTop (𝓝 0))
    (hdeep : ∀ᶠ j in atTop, deepInterior (Ω : Set (E d)) (error j) ⊆ D j)
    (K : Set (E d)) (hK : IsCompact K) (hinside : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ j in atTop, K ⊆ D j := by
  obtain ⟨δ, hδ, hclear⟩ := compact_uniform_clearance hfront K hK hinside
  filter_upwards [herror.eventually (Iio_mem_nhds hδ), hdeep] with j hj hD
  intro x hx
  exact hD ⟨(hclear hx).1, hj.trans (hclear hx).2⟩

end RitzPk.Completion
