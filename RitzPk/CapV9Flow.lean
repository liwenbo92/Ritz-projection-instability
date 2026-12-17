import RitzPk.InnerV9Main
import RitzPk.Completion.Public.QualitativeR64Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Fold.Inner
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public QualitativeFlow FixedFlowHeight P18 GaugeLevel
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {X : Base Ω} {K : ℝ≥0}
theorem bind_flow [NeZero d] (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (X : Base Ω) :
    ∃ P : FixedFlowHeight Ω, P.proxy = X.B.proxy ∧ (∀ u, P.subgraph u = X.B.below u) ∧
      ∀ p, X.B.g p = 0 → P.height p = X.b p := by
  let A := X.A
  let B := X.B
  have hp := B.proxy_nonempty hd hΩ hne
  obtain ⟨b,l,K,hl,hle,hK,hb⟩ := B.height_exists
  have hbound (p : E d) (h : B.g p = 0) : |b p| ≤ B.T := by
    obtain ⟨h₁,h₂⟩ := (hb p h).1
    rw [abs_of_pos (hl.trans_le h₁)]
    exact h₂.trans (half_le_self B.time_pos.le)
  have hdomeq : (Ω : Set (E d)) = B.below b := by
    refine B.below_eq _ b (B.core_inside.trans B.proxy_subset) Subset.rfl
      (fun p h => (le_abs_self _).trans (hbound p h)) ?_
    intro p h t ht
    exact (A.inside _).trans ((hb p h).2 t ht).1
  have hedge := B.target_edge b hbound (fun p h t ht => ((hb p h).2 t ht).2)
  refine ⟨{
    proxy := B.proxy
    proxyBounded := hΩ.subset B.proxy_subset
    proxyNonempty := hp
    proxySmooth := B.proxy_smooth
    core := B.core
    coreCompact := B.core_compact hΩ
    coreNonempty := B.core_nonempty hp
    coreInside := B.core_inside
    a := B.T
    R := B.T
    lower := l
    upper := B.T/2
    a_pos := B.time_pos
    lower_pos := hl
    lower_upper := hle
    upper_R := half_lt_self B.time_pos
    flow := fun w => A.ray w.1 w.2
    smoothNeighborhood := univ
    smoothNeighborhood_open := isOpen_univ
    smoothNeighborhood_contains := subset_univ _
    smooth := A.ray_smooth.contDiffOn
    initial := fun p _ => A.ray_zero p
    metricConstant := GaugeLevel.tubeCost A
    metricConstant_pos := GaugeLevel.tubeCost_pos A
    metric := fun x hx y hy => B.tube_metric x y ((B.proxy_edge _).mp hx.1) hx.2
      ((B.proxy_edge _).mp hy.1) hy.2
    height := b
    heightLip := K
    heightLipschitz := hK.mono (fun p h => (B.proxy_edge p).mp h)
    heightRange := fun p h => (hb p ((B.proxy_edge p).mp h)).1
    proxy_eq := B.proxy_eq
    domain_eq := hdomeq
    boundary_eq := hedge },rfl,fun _ => rfl,?_⟩
  intro p hp
  exact ((X.side p hp _ (hbound p hp)).2).mp ((A.edge _).mpr (((hb p hp).2 _ (hbound p hp)).2.mpr rfl))

theorem lift_cap (P : FixedFlowHeight Ω) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ 2*a ≤ P.lower/2 ∧
    ∃ D : TopologicalSpace.Opens (E d), ∃ T : FixedFlowHeight D,
      T.proxy = P.proxy ∧ T.lower = P.lower ∧
      T.height = (fun p => P.height p+a) ∧ ∀ u, T.subgraph u = P.subgraph u := by
  let a := min (P.lower/4) (((wider P).upper-P.upper)/2)
  have hmargin : P.upper < (wider P).upper := by
    change P.upper < (P.upper+P.R)/2
    linarith only [P.upper_R]
  have ha : 0 < a :=
    lt_min (div_pos P.lower_pos (by norm_num)) (half_pos (sub_pos.mpr hmargin))
  have hlo : 2*a ≤ P.lower/2 := by
    linarith only [show a ≤ P.lower/4 from min_le_left _ _]
  let u := fun p => P.height p+a
  have hlip : LipschitzOnWith P.heightLip u (frontier (P.proxy : Set (E d))) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp z hz
    unfold u
    rw [dist_add_right]
    exact P.heightLipschitz.dist_le_mul p hp z hz
  have hr (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
      P.lower ≤ u p ∧ u p ≤ (wider P).upper := by
    unfold u
    have he : a ≤ ((wider P).upper-P.upper)/2 := min_le_right _ _
    exact ⟨(P.heightRange p hp).1.trans (le_add_of_nonneg_right ha.le),
      by linarith only [he,hmargin,(P.heightRange p hp).2]⟩
  obtain ⟨K,_,make⟩ := two_sided_transport (wider P) hd P.heightLip
  obtain ⟨W,hW⟩ := make u a ha.le hlo hlip (by
    intro p hp
    refine ⟨?_,(hr p hp).2⟩
    change dist (P.height p+a) (P.height p) ≤ a
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos ha])
  let D : TopologicalSpace.Opens (E d) := ⟨P.subgraph u,hW.isOpen⟩
  let T : FixedFlowHeight D := {
    proxy := P.proxy
    proxyBounded := P.proxyBounded
    proxyNonempty := P.proxyNonempty
    proxySmooth := P.proxySmooth
    core := P.core
    coreCompact := P.coreCompact
    coreNonempty := P.coreNonempty
    coreInside := P.coreInside
    a := P.a
    R := P.R
    lower := P.lower
    upper := (wider P).upper
    a_pos := P.a_pos
    lower_pos := P.lower_pos
    lower_upper := (wider P).lower_upper
    upper_R := (wider P).upper_R
    flow := P.flow
    smoothNeighborhood := P.smoothNeighborhood
    smoothNeighborhood_open := P.smoothNeighborhood_open
    smoothNeighborhood_contains := P.smoothNeighborhood_contains
    smooth := P.smooth
    initial := P.initial
    metricConstant := P.metricConstant
    metricConstant_pos := P.metricConstant_pos
    metric := P.metric
    height := u
    heightLip := P.heightLip
    heightLipschitz := hlip
    heightRange := hr
    proxy_eq := P.proxy_eq
    domain_eq := rfl
    boundary_eq := hW.frontier_eq }
  exact ⟨a,ha,hlo,D,T,rfl,rfl,rfl,fun _ => rfl⟩

end RitzPk.FitV9.Tube.Fold.Inner
end
