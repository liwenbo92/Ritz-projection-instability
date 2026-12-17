import RitzPk.Completion.Public.FlowContracts
import RitzPk.Completion.Geometry.AtlasGauge
import RitzPk.Completion.Geometry.GaugeHeight
import RitzPk.Completion.Geometry.GaugeMetric
import RitzPk.Completion.Geometry.GaugeRegions

/-!
# A fixed smooth inner proxy and a single embedded cylinder
All choices are made from the supplied bounded open Lipschitz set before
solution degree, grading, surface refinement or stage selection. Straight
rays give the required smooth map. No semigroup property is in the
contract. The occupied set and frontier are identified separately.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Metric
open RitzPk.Completion.Geometry.P18
open scoped NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem fixed_flow_with_proxy (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    {A : RoughGauge Ω} (B : GaugeLevel A) :
    ∃ P : FixedFlowHeight Ω, P.proxy = B.proxy := by
  letI : NeZero d := ⟨hd.ne'⟩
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
    boundary_eq := hedge },rfl⟩

theorem fixed_flow_of_level (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    {A : RoughGauge Ω} (B : GaugeLevel A) : Nonempty (FixedFlowHeight Ω) := by
  obtain ⟨P,_⟩ := fixed_flow_with_proxy hd hΩ hne B
  exact ⟨P⟩

theorem fixed_flow_of_lipschitz (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    Nonempty (FixedFlowHeight Ω) := by
  obtain ⟨A⟩ := roughGauge_exists hd hΩ hne hLip
  obtain ⟨B⟩ := A.level_exists
  exact fixed_flow_of_level hd hΩ hne B

end RitzPk.Completion.Public
