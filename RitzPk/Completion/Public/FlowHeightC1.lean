import RitzPk.Completion.Public.FlowTransverse
import RitzPk.Completion.Geometry.ScalarImplicit
import RitzPk.Completion.Geometry.CompactExtension
import RitzMain.Realization.UniformPerturbedBoundaryCharts

/-!
# The actual hitting height has an ambient C¹ extension near the proxy frontier

No global inverse of the flow on an ambient open set is assumed.
Only scalar transversality at the hitting points is needed. Local root
uniqueness identifies each germ on the actual proxy frontier. The germs
can disagree away from it, so use a finite smooth gluing there.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem oneSided_lipschitz_of_C1
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 1) :
    HasOneSidedLipschitzBoundary (Ω : Set (E d)) := by
  intro z hz
  obtain ⟨G,hG⟩ := hreg z hz
  have hc : ContDiffOn ℝ 1 G.height (ball 0 G.radius) := by simpa using hG
  have ha := hc.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self G.radius_pos))
  obtain ⟨M,V,hV,hL⟩ := ha.exists_lipschitzOnWith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨G.restrictRadius (min r G.radius) (lt_min hr G.radius_pos) (min_le_right _ _),
    M,hL.mono ((ball_subset_ball (min_le_left r G.radius)).trans hball)⟩

namespace FixedFlowHeight

variable (P : FixedFlowHeight Ω)

theorem true_cap_mem (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    P.flow (p,P.height p) ∈ frontier (Ω : Set (E d)) := by
  rw [P.boundary_eq]
  exact ⟨p,hp,rfl⟩

theorem flow_at_cap (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    ContDiffAt ℝ 2 P.flow (p,P.height p) := by
  have hU : (p,P.height p) ∈ P.smoothNeighborhood :=
    P.smoothNeighborhood_contains (P.strip_subset_tube
      ⟨hp,P.lower_pos.le.trans (P.heightRange p hp).1,(P.heightRange p hp).2⟩)
  exact (P.smooth.contDiffAt (P.smoothNeighborhood_open.mem_nhds hU)).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

/-- Both regularity classes use the same uniqueness neighborhood argument. -/
theorem trace_eq_of_unique (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d)))
    (G : BoundaryGraph (Ω : Set (E d)) (P.flow (p,P.height p)))
    (hG : ContDiffOn ℝ 1 G.height (ball 0 G.radius)) (g : E d → ℝ)
    (huniq : ∀ᶠ w : E d × ℝ in 𝓝 (p,P.height p),
      boundaryResidual G (P.flow w) = 0 → g w.1 = w.2) :
    g =ᶠ[𝓝[frontier (P.proxy : Set (E d))] p] P.height := by
  let Γ := frontier (P.proxy : Set (E d))
  have ht : Tendsto (fun q => (q,P.height q)) (𝓝[Γ] p) (𝓝 (p,P.height p)) :=
    (show Tendsto (fun q : E d => q) (𝓝[Γ] p) (𝓝 p) from tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      (P.heightLipschitz.continuousOn p hp)
  have hnear : ∀ᶠ q in 𝓝[Γ] p, P.flow (q,P.height q) ∈ ball (P.flow (p,P.height p)) G.radius :=
    ((P.flow_at_cap p hp).continuousAt.tendsto.comp ht).eventually (ball_mem_nhds _ G.radius_pos)
  filter_upwards [self_mem_nhdsWithin,ht.eventually huniq,hnear] with q hq hu hqz
  exact hu (boundaryResidual_zero G hG hqz (P.true_cap_mem q hq))

/-- The unknown is the actual time on the original fibre. The implicit
solution is identified only along the frontier on which the height is
known to be continuous. -/
theorem height_local_C1 (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 1)
    (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    ∃ g : E d → ℝ, ContDiffAt ℝ 1 g p ∧
      g =ᶠ[𝓝[frontier (P.proxy : Set (E d))] p] P.height := by
  obtain ⟨G,hgraph⟩ := hreg _ (P.true_cap_mem p hp)
  have hG : ContDiffOn ℝ 1 G.height (ball 0 G.radius) := by simpa using hgraph
  let F := boundaryResidual G ∘ P.flow
  have hF : ContDiffAt ℝ 1 F (p,P.height p) :=
    ((boundaryResidual_regular G hG).contDiffAt (ball_mem_nhds _ G.radius_pos)).comp
      (p,P.height p) ((P.flow_at_cap p hp).of_le (by norm_num))
  obtain ⟨g,hg,hu⟩ := scalar_implicit F p (P.height p) hF
    (boundaryResidual_center G) (P.boundaryResidual_transverse p hp G hG)
  exact ⟨g,hg,P.trace_eq_of_unique p hp G hG g hu⟩

/-- One extension can be chosen before choosing a surface hierarchy. -/
theorem height_extension_C1 (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 1) :
    ∃ g : E d → ℝ, ∃ V : Set (E d), IsOpen V ∧ frontier (P.proxy : Set (E d)) ⊆ V ∧
      ContDiffOn ℝ 1 g V ∧ EqOn g P.height (frontier (P.proxy : Set (E d))) :=
  compact_c1_extension
    (P.proxyBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    P.height (P.height_local_C1 hreg)

/-- Only the supplied closed-face extension is used. Neither regularity
of the volume charts across a seam nor equality off the face is needed. -/
theorem macro_C1_of_regular (Q : SurfaceP1Hierarchy P.proxy)
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 1) : MacroHeightC1 P Q := by
  obtain ⟨g,V,hV,hsub,hg,he⟩ := P.height_extension_C1 hreg
  intro i s hs
  let e := Q.initial.boundaryRegular i s hs
  let U := e.neighborhood ∩ e.map ⁻¹' V
  have hf : ContDiffOn ℝ 2 e.map e.neighborhood := by simpa using e.regular
  have hu : IsOpen U := hf.continuousOn.isOpen_inter_preimage e.neighborhood_open hV
  have hm : MapsTo e.map (Q.initial.mesh.referenceFace i s)
      (frontier (P.proxy : Set (E d))) := by
    intro x hx
    rw [e.agrees hx]
    exact hs ⟨x,hx,rfl⟩
  have hc : Q.initial.mesh.referenceFace i s ⊆ U :=
    fun _ hx => ⟨e.contains hx,hsub (hm hx)⟩
  have h1 : ContDiffOn ℝ 1 e.map U :=
    (hf.mono (show U ⊆ e.neighborhood from inter_subset_left)).of_le (by norm_num)
  refine ⟨⟨g ∘ e.map,U,hu,hc,hg.comp h1 (fun _ hx => hx.2),?_⟩⟩
  intro x hx
  exact (he (hm hx)).trans (congrArg P.height (e.agrees hx))

end FixedFlowHeight
end RitzPk.Completion.Public
