import RitzPk.Completion.Public.FlowContracts
import RitzMain.Realization.ConvexCellLevelClassification

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (P : FixedFlowHeight Ω)

theorem strip_eq (h : E d → ℝ) (hh : ∀ p ∈ frontier (P.proxy : Set (E d)), 0 < h p) :
    P.subgraph h = (P.proxy : Set (E d)) ∪ P.flow ''
      {x | x.1 ∈ frontier (P.proxy : Set (E d)) ∧ 0 ≤ x.2 ∧ x.2 < h x.1} := by
  ext y
  constructor
  · rintro (hc | ⟨x,⟨hp,ha,hu⟩,rfl⟩)
    · exact Or.inl (P.coreInside hc)
    · rcases lt_or_ge x.2 0 with ht | ht
      · left
        rw [P.proxy_eq]
        exact Or.inr ⟨x,⟨hp,ha,ht⟩,rfl⟩
      · exact Or.inr ⟨x,⟨hp,ht,hu⟩,rfl⟩
  · rintro (hy | ⟨x,⟨hp,ht,hu⟩,rfl⟩)
    · rw [P.proxy_eq] at hy
      rcases hy with hc | ⟨x,⟨hp,ha,ht⟩,rfl⟩
      · exact Or.inl hc
      · exact Or.inr ⟨x,⟨hp,ha,ht.trans (hh _ hp)⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hp,(neg_neg_of_pos P.a_pos).trans_le ht,hu⟩,rfl⟩

theorem strip_subset_tube :
    frontier (P.proxy : Set (E d)) ×ˢ Icc (0 : ℝ) P.upper ⊆
      frontier (P.proxy : Set (E d)) ×ˢ Icc (-P.a) P.R := by
  rintro x ⟨hp,hl,hu⟩
  exact ⟨hp,(neg_neg_of_pos P.a_pos).le.trans hl,hu.trans P.upper_R.le⟩

theorem strip_injective :
    InjOn P.flow (frontier (P.proxy : Set (E d)) ×ˢ Icc (0 : ℝ) P.upper) := by
  intro x hx y hy hxy
  have h := (P.metric x (P.strip_subset_tube hx) y (P.strip_subset_tube hy)).1
  rw [hxy,dist_self] at h
  have hle := (div_le_iff₀ P.metricConstant_pos).mp h
  rw [zero_mul] at hle
  exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)

/-- The co-Lipschitz inequality on the closed cylinder already gives
the gap to every point at time zero. -/
theorem strip_frontier_distance (x : E d × ℝ)
    (hx : x ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0 : ℝ) P.upper)
    (z : E d) (hz : z ∈ frontier (P.proxy : Set (E d))) :
    x.2/P.metricConstant ≤ dist (P.flow x) z := by
  have h0 : (z,(0:ℝ)) ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0 : ℝ) P.upper :=
    ⟨hz,le_rfl,P.lower_pos.le.trans P.lower_upper⟩
  have h := (P.metric x (P.strip_subset_tube hx) (z,0) (P.strip_subset_tube h0)).1
  rw [P.initial z hz] at h
  have hs : x.2 ≤ dist x (z,0) := by
    rw [Prod.dist_eq]
    apply le_trans _ (le_max_right _ _)
    change x.2 ≤ dist x.2 0
    rw [Real.dist_eq,sub_zero]
    exact le_abs_self _
  exact (div_le_div_of_nonneg_right hs P.metricConstant_pos.le).trans h

/-- Use the entire interval of positive times, including those beyond
the true height. Avoidance of time zero does not by itself pick a side. -/
theorem positive_fiber_exterior (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d)))
    (t : ℝ) (ht : t ∈ Ioc 0 P.upper) :
    P.flow (p,t) ∉ closure (P.proxy : Set (E d)) := by
  let γ := fun r : ℝ => P.flow (p,r)
  let I := Ioc (0 : ℝ) P.upper
  have hstrip (r : ℝ) (hr : r ∈ I) :
      (p,r) ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0 : ℝ) P.upper :=
    ⟨hp,hr.1.le,hr.2⟩
  have hγ : ContinuousOn γ I := by
    apply P.smooth.continuousOn.comp
      (show ContinuousOn (fun r : ℝ => (p,r)) I from
        (continuous_const.prodMk continuous_id).continuousOn)
    intro r hr
    exact P.smoothNeighborhood_contains (P.strip_subset_tube (hstrip r hr))
  have havoid : Disjoint (γ '' I) (frontier (P.proxy : Set (E d))) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨r,hr,rfl⟩ hz
    have h := P.strip_frontier_distance (p,r) (hstrip r hr) (γ r) hz
    change r/P.metricConstant ≤ dist (γ r) (γ r) at h
    rw [dist_self] at h
    exact (div_pos hr.1 P.metricConstant_pos).not_ge h
  have hconn : IsPreconnected (γ '' I) := isPreconnected_Ioc.image γ hγ
  rcases preconnected_subset_or_disjoint_closure_of_disjoint_frontier
      hconn P.proxy.isOpen havoid with hin | hout
  · have htime : P.height p ∈ I :=
      ⟨P.lower_pos.trans_le (P.heightRange p hp).1,(P.heightRange p hp).2⟩
    have hproxy : (P.proxy : Set (E d)) ⊆ (Ω : Set (E d)) := by
      have he : (Ω : Set (E d)) = P.subgraph P.height := P.domain_eq
      rw [he,P.strip_eq P.height (fun q hq => P.lower_pos.trans_le (P.heightRange q hq).1)]
      exact subset_union_left
    have hb : γ (P.height p) ∈ frontier (Ω : Set (E d)) := by
      rw [P.boundary_eq]
      exact ⟨p,hp,rfl⟩
    rw [Ω.isOpen.frontier_eq] at hb
    exact (hb.2 (hproxy (hin ⟨P.height p,htime,rfl⟩))).elim
  · exact Set.disjoint_left.mp hout (mem_image_of_mem γ ht)

theorem strip_outside (x : E d × ℝ)
    (hx : x ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0 : ℝ) P.upper) :
    P.flow x ∉ (P.proxy : Set (E d)) := by
  rcases x with ⟨p,t⟩
  change p ∈ frontier (P.proxy : Set (E d)) ∧ 0 ≤ t ∧ t ≤ P.upper at hx
  rcases hx.2.1.eq_or_lt with he | ht
  · subst t
    rw [P.initial _ hx.1]
    have hp := hx.1
    rw [P.proxy.isOpen.frontier_eq] at hp
    exact hp.2
  · exact fun h => P.positive_fiber_exterior p hx.1 t ⟨ht,hx.2.2⟩ (subset_closure h)

theorem strip_separated (x : E d × ℝ)
    (hx : x ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0 : ℝ) P.upper)
    (y : E d) (hy : y ∈ (P.proxy : Set (E d))) :
    x.2 ≤ P.metricConstant * dist (P.flow x) y := by
  rw [mul_comm,← div_le_iff₀ P.metricConstant_pos]
  by_contra! h
  let B := ball (P.flow x) (x.2/P.metricConstant)
  have havoid : Disjoint B (frontier (P.proxy : Set (E d))) := by
    apply Set.disjoint_left.mpr
    intro z hz hzF
    have hlt : dist (P.flow x) z < x.2/P.metricConstant := by
      rw [dist_comm]
      exact hz
    exact (P.strip_frontier_distance x hx z hzF).not_gt hlt
  rcases convex_subset_or_disjoint_closure_of_disjoint_frontier
      (convex_ball _ _) P.proxy.isOpen havoid with hin | hout
  · exact P.strip_outside x hx (hin (mem_ball_self (dist_nonneg.trans_lt h)))
  · have hyB : y ∈ B := by
      change dist y (P.flow x) < x.2/P.metricConstant
      rwa [dist_comm]
    exact Set.disjoint_left.mp hout hyB (subset_closure hy)

end RitzPk.Completion.Public.FixedFlowHeight
