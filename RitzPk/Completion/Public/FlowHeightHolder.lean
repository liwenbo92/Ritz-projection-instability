import RitzPk.Completion.Public.FlowHeightC1
import RitzPk.Completion.Geometry.CompactHolderBound
import RitzPk.Completion.Geometry.CompactHolderExtension
import RitzPk.Completion.Geometry.HolderImplicit

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open RitzPk.Completion.Geometry
open scoped Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {α : ℝ}

theorem chart_height_jet {f : E d → ℝ} {U : Set (E d)} {x : E d}
    (hx : U ∈ 𝓝 x) (hc : ContDiffOn ℝ 1 f U) (h : TopDerivativeHolder 1 α f U) :
    HolderJet α f x := by
  obtain ⟨C,hC,hpair⟩ := h
  refine ⟨hc.contDiffAt hx,C,hC,U,hx,?_⟩
  intro y hy z hz
  have he : ‖fderiv ℝ f y - fderiv ℝ f z‖ =
      ‖iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f z‖ := by
    simpa only [iteratedFDerivWithin_univ,fderivWithin_univ,dist_eq_norm] using
      (dist_iteratedFDerivWithin_one (𝕜 := ℝ) (s := Set.univ) (t := Set.univ)
        (x := y) (y := z) f f uniqueDiffWithinAt_univ uniqueDiffWithinAt_univ).symm
  exact he.trans_le (hpair y hy z hz)

theorem residual_jet (hα : 0 < α) (hα1 : α ≤ 1) {z : E d}
    (G : BoundaryGraph (Ω : Set (E d)) z)
    (hG : ContDiffOn ℝ 1 G.height (ball 0 G.radius))
    (hH : TopDerivativeHolder 1 α G.height (ball 0 G.radius)) :
    HolderJet α (boundaryResidual G) z := by
  have hl : ContDiff ℝ 2 (fun x : E d => x-z) := contDiff_id.sub contDiff_const
  have hn : ContDiff ℝ 2 (fun x : E d => inner ℝ G.axis (x-z)) :=
    (innerSL ℝ G.axis).contDiff.comp hl
  let T := ContinuousLinearMap.id ℝ (E d) - (innerSL ℝ G.axis).smulRight G.axis
  let u := fun x : E d => tangentPart G.axis (x-z)
  have ht : ContDiff ℝ 2 u := T.contDiff.comp hl
  have hu : ball (0 : E d) G.radius ∈ 𝓝 (u z) := by
    simpa only [u,sub_self,tangentPart,inner_zero_right,zero_smul,sub_zero] using
      (ball_mem_nhds (0 : E d) G.radius_pos)
  have hb := chart_height_jet hu hG hH
  exact (HolderJet.of_C2 (hn.contDiffAt (x := z)) hα hα1).sub
    (hb.comp (HolderJet.of_C2 ht.contDiffAt hα hα1) hα)

variable (P : FixedFlowHeight Ω)

theorem height_local_holder (hα : 0 < α) (hα1 : α ≤ 1)
    (hreg : HasIntrinsicHolderBoundary Ω 1 α)
    (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    ∃ g : E d → ℝ, HolderJet α g p ∧
      g =ᶠ[𝓝[frontier (P.proxy : Set (E d))] p] P.height := by
  obtain ⟨G,hgraph,hH⟩ := hreg _ (P.true_cap_mem p hp)
  have hG : ContDiffOn ℝ 1 G.height (ball 0 G.radius) := by simpa using hgraph
  let F := boundaryResidual G ∘ P.flow
  have hF : HolderJet α F (p,P.height p) :=
    (residual_jet hα hα1 G hG hH).comp (HolderJet.of_C2 (P.flow_at_cap p hp) hα hα1) hα
  obtain ⟨g,hg,hu⟩ := holder_scalar_implicit hα hα1 F p (P.height p) hF
    (boundaryResidual_center G) (P.boundaryResidual_transverse p hp G hG)
  exact ⟨g,hg,P.trace_eq_of_unique p hp G hG g hu⟩

theorem height_extension_holder (hα : 0 < α) (hα1 : α ≤ 1)
    (hreg : HasIntrinsicHolderBoundary Ω 1 α) :
    ∃ g : E d → ℝ, (∀ x, HolderJet α g x) ∧ EqOn g P.height (frontier (P.proxy : Set (E d))) :=
  compact_holder_extension_global hα hα1
    (P.proxyBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    P.height (P.height_local_holder hα hα1 hreg)

theorem macro_holder_of_regular (Q : SurfaceP1Hierarchy P.proxy)
    (hα : 0 < α) (hα1 : α ≤ 1) (hreg : HasIntrinsicHolderBoundary Ω 1 α) :
    MacroHeightHolder P Q α := by
  obtain ⟨g,hg,he⟩ := P.height_extension_holder hα hα1 hreg
  intro i s hs
  let e := Q.initial.boundaryRegular i s hs
  have hf : ContDiffOn ℝ 2 e.map e.neighborhood := by simpa using e.regular
  have hj (x : E d) (hx : x ∈ e.neighborhood) : HolderJet α (g ∘ e.map) x :=
    (hg (e.map x)).comp
      (HolderJet.of_C2 (hf.contDiffAt (e.neighborhood_open.mem_nhds hx)) hα hα1) hα
  let f : HeightC1Extension (Q.initial.mesh.T i) (Q.initial.mesh.referenceFace i s) P.height :=
    { value := g ∘ e.map
      neighborhood := e.neighborhood
      neighborhood_open := e.neighborhood_open
      contains := e.contains
      regular := fun x hx => (hj x hx).1.contDiffWithinAt
      agrees := by
        intro x hx
        change g (e.map x) = _
        rw [e.agrees hx]
        exact he (hs ⟨x,hx,rfl⟩) }
  have hc : IsCompact (Q.initial.mesh.referenceFace i s) :=
    Q.patch_compact ⟨(i,s),hs⟩
  exact ⟨f,HolderJet.on_compact hα hc (fun x hx => hj x (e.contains hx))⟩

end RitzPk.Completion.Public.FixedFlowHeight
