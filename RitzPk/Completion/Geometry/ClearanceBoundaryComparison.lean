import RitzPk.Completion.Geometry.ClearanceSubmesh
import RitzPk.Completion.Public.ThicknessGauge

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Metric Filter
open RitzPk.Completion.Public
open scoped Topology ENNReal

variable {d : ℕ} {Ω U : TopologicalSpace.Opens (E d)}

/-- A whole strict core inside U controls the distance from its actual
frontier to the actual ambient frontier. -/
theorem frontier_clearance_le_of_deepCore {T : ℝ}
    (hinside : closure (U : Set (E d)) ⊆ (Ω : Set (E d)))
    (hdeep : deepInterior (Ω : Set (E d)) T ⊆ (U : Set (E d)))
    {x : E d} (hx : x ∈ frontier (U : Set (E d))) :
    infDist x (frontier (Ω : Set (E d))) ≤ T := by
  by_contra hn
  have hxU := hdeep ⟨hinside (frontier_subset_closure hx), lt_of_not_ge hn⟩
  exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr U.isOpen)) hx hxU

/-- The opposite boundary direction compares with the same actual core.
It does not require the ambient boundary to have an interior ball. -/
theorem frontier_infDist_le_deepCore_infDist {T : ℝ}
    (hinside : closure (U : Set (E d)) ⊆ (Ω : Set (E d)))
    (hdeep : deepInterior (Ω : Set (E d)) T ⊆ (U : Set (E d)))
    (hcore : (deepInterior (Ω : Set (E d)) T).Nonempty)
    {y : E d} (hy : y ∈ frontier (Ω : Set (E d))) :
    infDist y (frontier (U : Set (E d))) ≤
      infDist y (deepInterior (Ω : Set (E d)) T) := by
  have hyout : y ∉ (U : Set (E d)) := by
    intro hyU
    exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen))
      hy (hinside (subset_closure hyU))
  apply (le_infDist hcore).mpr
  intro z hz
  exact frontier_distance_le_inner_distance U hyout (hdeep hz)

/-- The upper boundary estimate has the unaltered upper threshold T.
The lower bound T ≤ gauge(T) pays for the inner boundary direction. -/
theorem hausdorffDist_le_thicknessGauge_of_deepCore
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hfront : (frontier (Ω : Set (E d))).Nonempty) {T : ℝ}
    (hinside : closure (U : Set (E d)) ⊆ (Ω : Set (E d)))
    (hdeep : deepInterior (Ω : Set (E d)) T ⊆ (U : Set (E d)))
    (hcore : (deepInterior (Ω : Set (E d)) T).Nonempty) :
    hausdorffDist (frontier (U : Set (E d))) (frontier (Ω : Set (E d))) ≤
      thicknessGauge Ω T := by
  apply hausdorffDist_le_of_infDist (thicknessGauge_nonneg hΩ hfront T)
  · intro x hx
    exact (frontier_clearance_le_of_deepCore hinside hdeep hx).trans
      (threshold_le_thicknessGauge hΩ hfront T hcore)
  · intro y hy
    exact (frontier_infDist_le_deepCore_infDist hinside hdeep hcore hy).trans
      (infDist_le_thicknessGauge hΩ T hy)

/-- If the whole closed inner domain has strict clearance t, its
boundary distance is at least the original thickness gauge at t. -/
theorem thicknessGauge_le_hausdorffDist_of_strictClearance
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (hUcompact : IsCompact (closure (U : Set (E d))))
    (hUfront : (frontier (U : Set (E d))).Nonempty) {t : ℝ}
    (hclear : closure (U : Set (E d)) ⊆ deepInterior (Ω : Set (E d)) t) :
    thicknessGauge Ω t ≤
      hausdorffDist (frontier (U : Set (E d))) (frontier (Ω : Set (E d))) := by
  have hsub : frontier (U : Set (E d)) ⊆ deepInterior (Ω : Set (E d)) t :=
    frontier_subset_closure.trans hclear
  have hfin : hausdorffEDist (frontier (Ω : Set (E d)))
      (frontier (U : Set (E d))) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hfront hUfront
      (hΩ.closure.subset frontier_subset_closure)
      (hUcompact.isBounded.subset frontier_subset_closure)
  apply thicknessGauge_le_of_boundary_bound hfront
  intro y hy
  calc
    infDist y (deepInterior (Ω : Set (E d)) t) ≤
        infDist y (frontier (U : Set (E d))) :=
      infDist_le_infDist_of_subset hsub hUfront
    _ ≤ hausdorffDist (frontier (Ω : Set (E d)))
        (frontier (U : Set (E d))) := infDist_le_hausdorffDist_of_mem hy hfin
    _ = _ := hausdorffDist_comm

/-- Both gauge arguments remain literal. This is the geometric comparison
needed by an exact cube clock, but does not assert such a clock exists. -/
theorem clearance_boundary_gauge_sandwich
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (hUcompact : IsCompact (closure (U : Set (E d))))
    (hUfront : (frontier (U : Set (E d))).Nonempty) {t T : ℝ}
    (hclear : closure (U : Set (E d)) ⊆ deepInterior (Ω : Set (E d)) t)
    (hdeep : deepInterior (Ω : Set (E d)) T ⊆ (U : Set (E d)))
    (hcore : (deepInterior (Ω : Set (E d)) T).Nonempty) :
    thicknessGauge Ω t ≤
        hausdorffDist (frontier (U : Set (E d))) (frontier (Ω : Set (E d))) ∧
      hausdorffDist (frontier (U : Set (E d))) (frontier (Ω : Set (E d))) ≤
        thicknessGauge Ω T :=
  ⟨thicknessGauge_le_hausdorffDist_of_strictClearance hΩ hfront hUcompact hUfront hclear,
    hausdorffDist_le_thicknessGauge_of_deepCore hΩ hfront
      (fun _ hx => (hclear hx).1) hdeep hcore⟩

/-- All-later qualitative boundary convergence requires only the shrinking
upper clearance threshold. It makes no linear-rate claim for rough Ω. -/
theorem boundary_tendsto_zero_of_deepCores
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (D : ℕ → TopologicalSpace.Opens (E d)) (T : ℕ → ℝ)
    (hT : Tendsto T atTop (𝓝 0))
    (hinside : ∀ n, closure (D n : Set (E d)) ⊆ (Ω : Set (E d)))
    (hdeep : ∀ n, deepInterior (Ω : Set (E d)) (T n) ⊆ (D n : Set (E d)))
    (hcore : ∀ n, (deepInterior (Ω : Set (E d)) (T n)).Nonempty) :
    Tendsto (fun n => hausdorffDist (frontier (D n : Set (E d)))
      (frontier (Ω : Set (E d)))) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := thicknessGauge_small hΩ hfront ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hT.eventually (Iio_mem_nhds hδ))
  refine ⟨N, ?_⟩
  intro n hn
  have hbound := hausdorffDist_le_thicknessGauge_of_deepCore hΩ hfront
    (hinside n) (hdeep n) (hcore n)
  have hlt := hbound.trans_lt (hsmall (T n) (hN n hn))
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg] using hlt

end RitzPk.Completion.Geometry
