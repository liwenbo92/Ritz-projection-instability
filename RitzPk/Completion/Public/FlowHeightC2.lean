import RitzPk.Completion.Public.FlowHeightC1

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open RitzPk.Completion.Geometry
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {z : E d}

theorem boundaryResidual_regular_C2 (G : BoundaryGraph (Ω : Set (E d)) z)
    (hG : ContDiffOn ℝ 2 G.height (ball 0 G.radius)) :
    ContDiffOn ℝ 2 (boundaryResidual G) (ball z G.radius) := by
  have hsub : ContDiff ℝ 2 (fun x : E d => x-z) := contDiff_id.sub contDiff_const
  have hn : ContDiff ℝ 2 (fun x : E d => inner ℝ G.axis (x-z)) :=
    (innerSL ℝ G.axis).contDiff.comp hsub
  let T := ContinuousLinearMap.id ℝ (E d) - (innerSL ℝ G.axis).smulRight G.axis
  have ht : ContDiff ℝ 2 (fun x : E d => tangentPart G.axis (x-z)) :=
    T.contDiff.comp hsub
  refine hn.contDiffOn.sub (hG.comp ht.contDiffOn ?_)
  intro x hx
  apply tangentPart_mem_ball G.axis_unit
  simpa only [mem_ball,dist_eq_norm,sub_zero] using hx

variable (P : FixedFlowHeight Ω)

theorem height_local_C2 (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 2)
    (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    ∃ g : E d → ℝ, ContDiffAt ℝ 2 g p ∧
      g =ᶠ[𝓝[frontier (P.proxy : Set (E d))] p] P.height := by
  obtain ⟨G,hgraph⟩ := hreg _ (P.true_cap_mem p hp)
  have hG₂ : ContDiffOn ℝ 2 G.height (ball 0 G.radius) := by simpa using hgraph
  have hG : ContDiffOn ℝ 1 G.height (ball 0 G.radius) := hG₂.of_le (by norm_num)
  let F := boundaryResidual G ∘ P.flow
  have hF : ContDiffAt ℝ 2 F (p,P.height p) :=
    ((boundaryResidual_regular_C2 G hG₂).contDiffAt (ball_mem_nhds _ G.radius_pos)).comp
      (p,P.height p) (P.flow_at_cap p hp)
  obtain ⟨g,hg,_,_,hu⟩ := scalar_implicit_graph_of_order (n := 2) (by norm_num)
    F p (P.height p) hF
    (boundaryResidual_center G) (P.boundaryResidual_transverse p hp G hG)
  exact ⟨g,hg,P.trace_eq_of_unique p hp G hG g hu⟩

/-- One extension can be chosen before choosing a surface hierarchy. -/
theorem height_extension_C2 (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 2) :
    ∃ g : E d → ℝ, ∃ V : Set (E d), IsOpen V ∧ frontier (P.proxy : Set (E d)) ⊆ V ∧
      ContDiffOn ℝ 2 g V ∧ EqOn g P.height (frontier (P.proxy : Set (E d))) :=
  compact_scalar_extension_of_finite_order (n := 2) (ENat.ofNat_ne_top 2)
    (P.proxyBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    P.height (P.height_local_C2 hreg)

theorem actual_short : P.ShortHeight P.height P.heightLip := by
  refine ⟨P.heightLipschitz,?_⟩
  intro x _
  rw [sub_self]
  exact ⟨le_rfl,(half_pos P.lower_pos).le⟩

end RitzPk.Completion.Public.FixedFlowHeight
