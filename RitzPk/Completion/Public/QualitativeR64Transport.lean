import RitzPk.Completion.Public.QualitativeR64TransportPath
import RitzPk.Completion.Public.QualitativeR63Global
import RitzPk.Completion.Public.FlowCone

/-!
# Ambient transport to the interpolated graph and common boundary charts

The transported domain is the entire occupied side. A second application
to one fixed, slightly raised graph puts all late interpolants below the
same cap. This supplies uniform chart radii without requiring nesting or
clearance relative to the true domain.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry FixedFlowHeight
open scoped Classical NNReal Topology

variable {d m q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {K H : ℝ} {W : E d ≃ₜ E d}

set_option maxHeartbeats 1400000 in
/-- Both heights descend to P.height minus the common value budget.
The inverse motion on the way back has the same sup displacement as
the forward motion. -/
theorem two_sided_transport (P : FixedFlowHeight Ω) (hd : 0 < d) (L : ℝ≥0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : E d → ℝ) (c : ℝ), 0 ≤ c → 2*c ≤ P.lower/2 →
      LipschitzOnWith L u (frontier (P.proxy : Set (E d))) →
      (∀ p ∈ frontier (P.proxy : Set (E d)), dist (u p) (P.height p) ≤ c ∧
        u p ≤ P.upper) →
      ∃ W : E d ≃ₜ E d, GraphTransport P u K c W := by
  let B := max P.heightLip L
  obtain ⟨M,hM,lower⟩ := FibreMove.descend P hd B
  let K := max (4*M) (M*M)
  have hK : M*M ≤ K := le_max_right _ _
  refine ⟨K,(mul_pos hM hM).trans_le hK,?_⟩
  intro u c hc hc' hlip hgap
  let w := fun p => P.height p-c
  have h₁ : P.TubeHeight P.height B := by
    refine ⟨P.heightLipschitz.weaken (le_max_left _ _),?_⟩
    intro p hp
    exact ⟨(half_le_self P.lower_pos.le).trans (P.heightRange p hp).1,(P.heightRange p hp).2⟩
  have hw : P.TubeHeight w B := by
    refine ⟨?_,?_⟩
    · apply LipschitzOnWith.of_dist_le_mul
      intro p hp z hz
      unfold w
      rw [dist_sub_right]
      exact h₁.lip.dist_le_mul p hp z hz
    · intro p hp
      unfold w
      exact ⟨by linarith only [hc,hc',(P.heightRange p hp).1],
        (sub_le_self _ hc).trans (P.heightRange p hp).2⟩
  have hg (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
      0 ≤ u p-w p ∧ u p-w p ≤ 2*c := by
    have h := (hgap p hp).1
    rw [Real.dist_eq,abs_le] at h
    unfold w
    constructor <;> linarith only [h.1,h.2]
  have h₂ : P.TubeHeight u B :=
    ⟨hlip.weaken (le_max_right _ _),fun p hp =>
      ⟨(hw.range p hp).1.trans (sub_nonneg.mp (hg p hp).1),(hgap p hp).2⟩⟩
  obtain ⟨A,ha,ha₀,ha₁,ha₂⟩ := lower P.height w (2*c) (by positivity) hc' h₁ hw (by
    intro p hp
    unfold w
    constructor <;> linarith only [hc])
  obtain ⟨D,hd',hd₀,hd₁,hd₂⟩ := lower u w (2*c) (by positivity) hc' h₂ hw hg
  have hm := ha.trans hd'.symm
  have him : (A.trans D.symm) '' (Ω : Set (E d)) = P.subgraph u := by
    have hdom : (Ω : Set (E d)) = P.subgraph P.height := P.domain_eq
    rw [hdom]
    exact hm.image
  refine ⟨A.trans D.symm,him,hm.fixed_closure,hm.closed_chart
    (fun p hp => ⟨(h₁.pos p hp).le,(h₁.range p hp).2⟩)
    (fun p hp => ⟨(h₂.pos p hp).le,(h₂.range p hp).2⟩),?_,?_,?_,h₂.pos⟩
  · intro x
    have h : dist (D.symm (A x)) (A x) ≤ M*(2*c) := by
      have ht := hd₀ (D.symm (A x))
      rwa [D.apply_symm_apply,dist_comm] at ht
    calc
      _ ≤ dist (D.symm (A x)) (A x) + dist (A x) x := dist_triangle _ _ _
      _ ≤ M*(2*c)+M*(2*c) := add_le_add h (ha₀ x)
      _ = 4*M*c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hc
  · intro x y
    apply (hd₂ (A x) (A y)).trans
    apply (mul_le_mul_of_nonneg_left (ha₁ x y) hM.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK dist_nonneg
  · intro x y
    apply (ha₂ (D x) (D y)).trans
    apply (mul_le_mul_of_nonneg_left (hd₁ x y) hM.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK dist_nonneg

theorem global_transport (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 2 ≤ d) (hq : 0 < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop, ∃ W : E d ≃ₜ E d,
      GraphTransport P (globalHeight P Q m q) K (heightScale m) W := by
  obtain ⟨C,hC,L,hg⟩ := globalHeight_bounds P Q hd hq
  obtain ⟨B,hB,make⟩ := two_sided_transport (wider P) (by omega) L
  have hlim : Tendsto (fun m => 2*(C*heightScale m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (heightScale_tendsto_zero.const_mul C).const_mul 2
  let K := max B (B*C)
  have hK : B ≤ K := le_max_left _ _
  refine ⟨K,hB.trans_le hK,?_⟩
  filter_upwards [hg,hlim.eventually (Iio_mem_nhds (half_pos P.lower_pos))] with m hm hs
  obtain ⟨W,hW⟩ := make (globalHeight P Q m q) (C*heightScale m)
    (mul_pos hC (heightScale_pos m)).le (le_of_lt hs) hm.1
    (fun p hp => ⟨(hm.2 p hp).1,(hm.2 p hp).2.2.le⟩)
  refine ⟨W,hW.image,hW.fixed,hW.chart,?_,?_,?_,hW.positive⟩
  · intro x
    apply (hW.move x).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (heightScale_pos m).le
  · intro x y
    exact (hW.forward x y).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)
  · intro x y
    exact (hW.back x y).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)

theorem GraphTransport.projected (G : GraphTransport P (globalHeight P Q m q) K H W)
    (hq : 0 < q) (F : SurfaceFacet (P := P) Q m) {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    (p : ProjectedMap F b) (j : Fin (2^m))
    (x : E d) (hx : x ∈ affineBasisHull b) :
    W (p.original j x) = p.model j q x := by
  have he := G.chart (F.place j (p.param x))
    (P.normalized_layer_subset m j (F.layer j (p.maps hx)))
  unfold normalizedFlow at he
  rw [projected_globalHeight hq F p j hx] at he
  exact he

theorem GraphTransport.tile (G : GraphTransport P (globalHeight P Q m q) K H W)
    (hq : 0 < q) (F : SurfaceFacet (P := P) Q m) (p : F.Idx)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (j : Fin (2^m))
    (x : E d) (hx : x ∈ affineBasisHull b) :
    W (exactChart F p b j x) = middle F p b j q x :=
  G.projected hq F (ProjectedMap.standard F p b j) j x hx

/-- One fixed comparison domain contains every sufficiently late cap.
It has the same cylinder and the same proxy, with a larger upper budget. -/
private theorem raised (P : FixedFlowHeight Ω) (hd : 0 < d) :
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
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos ha] <;> exact le_rfl)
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

theorem global_charts (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 2 ≤ d) (hq : 0 < q) :
    ∃ R : ℝ, ∃ M : ℝ≥0, 0 < R ∧ ∀ᶠ m : ℕ in atTop,
      HasUniformLipschitzBoundary (P.subgraph (globalHeight P Q m q)) R M := by
  have hd' : 0 < d := by omega
  obtain ⟨a,ha,hs,D,T,hproxy,hlo,hheight,he⟩ := raised P hd'
  obtain ⟨C,hC,L,hg⟩ := globalHeight_bounds P Q hd hq
  obtain ⟨R,M,hR,hchart⟩ := T.uniform_subgraph_charts hd' L
  have hlim : Tendsto (fun m => C*heightScale m) atTop (𝓝 0) := by
    simpa only [mul_zero] using heightScale_tendsto_zero.const_mul C
  refine ⟨R,M,hR,?_⟩
  filter_upwards [hg,hlim.eventually (Iio_mem_nhds ha)] with m hm hm'
  rw [← he]
  apply hchart
  constructor
  · rw [hproxy]
    exact hm.1
  · rw [hproxy,hheight,hlo]
    intro p hp
    have h := (hm.2 p hp).1
    rw [Real.dist_eq,abs_le] at h
    change C*heightScale m < a at hm'
    constructor <;> linarith only [hs,hm',h.1,h.2]

end RitzPk.Completion.Public.QualitativeFlow
