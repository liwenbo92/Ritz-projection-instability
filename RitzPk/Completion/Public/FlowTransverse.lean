import RitzPk.Completion.Public.FlowCone
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {z : E d}

def boundaryResidual (G : BoundaryGraph (Ω : Set (E d)) z) (x : E d) : ℝ :=
  inner ℝ G.axis (x-z) - G.height (tangentPart G.axis (x-z))

theorem boundaryResidual_center (G : BoundaryGraph (Ω : Set (E d)) z) :
    boundaryResidual G z = 0 := by
  simp [boundaryResidual,tangentPart,G.height_zero]

theorem boundaryResidual_regular (G : BoundaryGraph (Ω : Set (E d)) z)
    (hG : ContDiffOn ℝ 1 G.height (ball 0 G.radius)) :
    ContDiffOn ℝ 1 (boundaryResidual G) (ball z G.radius) := by
  have hsub : ContDiff ℝ 1 (fun x : E d => x-z) := contDiff_id.sub contDiff_const
  have hn : ContDiff ℝ 1 (fun x : E d => inner ℝ G.axis (x-z)) :=
    (innerSL ℝ G.axis).contDiff.comp hsub
  let T := ContinuousLinearMap.id ℝ (E d) - (innerSL ℝ G.axis).smulRight G.axis
  have ht : ContDiff ℝ 1 (fun x : E d => tangentPart G.axis (x-z)) :=
    T.contDiff.comp hsub
  refine hn.contDiffOn.sub (hG.comp ht.contDiffOn ?_)
  intro x hx
  apply tangentPart_mem_ball G.axis_unit
  simpa only [mem_ball,dist_eq_norm,sub_zero] using hx

theorem residual_shift (G : BoundaryGraph (Ω : Set (E d)) z) (x : E d) (a : ℝ) :
    boundaryResidual G (x-a • G.axis) = boundaryResidual G x - a := by
  have he : x-a • G.axis-z = (x-z)-a • G.axis := by abel
  have ht : tangentPart G.axis (x-a • G.axis-z) = tangentPart G.axis (x-z) := by
    rw [← tangentProjection_coe G.axis G.axis_unit,← tangentProjection_coe G.axis G.axis_unit,
      he,map_sub,map_smul,tangentProjection_axis,smul_zero,sub_zero]
  have hn : inner ℝ G.axis (x-a • G.axis-z) = inner ℝ G.axis (x-z) - a := by
    simp [he,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,G.axis_unit]
  unfold boundaryResidual
  rw [ht,hn]
  ring

private theorem residual_negative (G : BoundaryGraph (Ω : Set (E d)) z)
    {x : E d} (hx : x ∈ ball z G.radius) :
    x ∈ (Ω : Set (E d)) ↔ boundaryResidual G x < 0 :=
  (G.mem_iff x hx).trans sub_neg.symm

/-- Local continuity of the residual suffices for this direction. -/
theorem boundaryResidual_zero (G : BoundaryGraph (Ω : Set (E d)) z)
    (hG : ContDiffOn ℝ 1 G.height (ball 0 G.radius))
    {x : E d} (hx : x ∈ ball z G.radius) (hf : x ∈ frontier (Ω : Set (E d))) :
    boundaryResidual G x = 0 := by
  rw [Ω.isOpen.frontier_eq] at hf
  have hc := ((boundaryResidual_regular G hG).contDiffAt (isOpen_ball.mem_nhds hx)).continuousAt
  refine le_antisymm ?_ (le_of_not_gt (fun h => hf.2 ((residual_negative G hx).mpr h)))
  by_contra! h
  have he : ∀ᶠ y in 𝓝 x, 0 < boundaryResidual G y := hc.eventually (Ioi_mem_nhds h)
  have hb : ∀ᶠ y in 𝓝 x, y ∈ ball z G.radius := isOpen_ball.mem_nhds hx
  have hfreq := mem_closure_iff_frequently.mp hf.1
  obtain ⟨y,hy,hpos,hball⟩ := (hfreq.and_eventually (he.and hb)).exists
  exact (not_lt_of_gt hpos) ((residual_negative G hball).mp hy)

/-- A zero of the chart equation is approachable from its occupied side. -/
theorem frontier_of_boundaryResidual_zero (G : BoundaryGraph (Ω : Set (E d)) z)
    {x : E d} (hx : x ∈ ball z G.radius) (he : boundaryResidual G x = 0) :
    x ∈ frontier (Ω : Set (E d)) := by
  rw [Ω.isOpen.frontier_eq]
  have hout : x ∉ (Ω : Set (E d)) := by
    intro h
    have hn := (residual_negative G hx).mp h
    rw [he] at hn
    exact (lt_irrefl _) hn
  refine ⟨Metric.mem_closure_iff.mpr ?_,hout⟩
  intro ε hε
  have ht : Tendsto (fun t : ℝ => x-t • G.axis) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x-t • G.axis) 0 :=
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul,sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, x-t • G.axis ∈ ball z G.radius :=
    ht.eventually (isOpen_ball.mem_nhds hx)
  have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, x-t • G.axis ∈ ball x ε :=
    ht.eventually (ball_mem_nhds x hε)
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht₀,hy,hd⟩ := (hmem.and (hb.and hc)).exists
  refine ⟨_,(residual_negative G hy).mpr ?_,(dist_comm _ _).trans_lt (mem_ball.mp hd)⟩
  rw [residual_shift,he]
  exact sub_neg.mpr ht₀

theorem slope_ne_zero {f : ℝ → ℝ} {a K : ℝ} (hK : 0 < K)
    (hf : DifferentiableAt ℝ f a) (ha : f a = 0)
    (hgap : ∀ᶠ s in 𝓝 a, |s-a| ≤ K * |f s|) : deriv f a ≠ 0 := by
  intro h
  have ht := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  rw [h] at ht
  have hu : ∀ᶠ s in 𝓝[≠] a, |slope f a s| < 1/K :=
    ht.abs.eventually (Iio_mem_nhds (by rw [abs_zero]; exact one_div_pos.mpr hK))
  have hg : ∀ᶠ s in 𝓝[≠] a, |s-a| ≤ K * |f s| :=
    hgap.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ s in 𝓝[≠] a, s ≠ a := self_mem_nhdsWithin
  obtain ⟨s,hs,hu',hg'⟩ := (hmem.and (hu.and hg)).exists
  have hp : 0 < |s-a| := abs_pos.mpr (sub_ne_zero.mpr hs)
  rw [slope_def_field,ha,sub_zero,abs_div,div_lt_iff₀ hp,one_div,← div_eq_inv_mul,
    lt_div_iff₀ hK,mul_comm] at hu'
  exact hg'.not_gt hu'

theorem boundaryResidual_transverse (P : FixedFlowHeight Ω) (p : E d)
    (hp : p ∈ frontier (P.proxy : Set (E d)))
    (G : BoundaryGraph (Ω : Set (E d)) (P.flow (p,P.height p)))
    (hG : ContDiffOn ℝ 1 G.height (ball 0 G.radius)) :
    deriv (fun s : ℝ => boundaryResidual G (P.flow (p,s))) (P.height p) ≠ 0 := by
  let a := P.height p
  let g := fun s : ℝ => P.flow (p,s)
  let f := fun s => boundaryResidual G (g s)
  have ht : a ∈ Ioo (-P.a) P.R :=
    ⟨(neg_neg_of_pos P.a_pos).trans (P.lower_pos.trans_le (P.heightRange p hp).1),
      (P.heightRange p hp).2.trans_lt P.upper_R⟩
  have hm := P.smoothNeighborhood_contains
    (show (p,a) ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (-P.a) P.R from
      ⟨hp,ht.1.le,ht.2.le⟩)
  have hline : ContDiff ℝ 1 (fun s : ℝ => (p,s)) := contDiff_const.prodMk contDiff_id
  have hg : DifferentiableAt ℝ g a :=
    ((P.smooth.contDiffAt (P.smoothNeighborhood_open.mem_nhds hm)).differentiableAt
      (by simp)).comp a (hline.differentiable (by norm_num) a)
  have hc : ContDiffAt ℝ 1 (boundaryResidual G) (g a) :=
    (boundaryResidual_regular G hG).contDiffAt (ball_mem_nhds _ G.radius_pos)
  have hf : DifferentiableAt ℝ f a := (hc.differentiableAt (by norm_num)).comp a hg
  have ha : f a = 0 := boundaryResidual_center G
  apply slope_ne_zero (P.cost_pos P.heightLip) hf ha
  have hcorr : ContinuousAt (fun s => g s-f s • G.axis) a :=
    hg.continuousAt.sub (hf.continuousAt.smul continuousAt_const)
  have hlim : Tendsto (fun s => g s-f s • G.axis) (𝓝 a) (𝓝 (g a)) := by
    simpa only [ha,zero_smul,sub_zero] using hcorr.tendsto
  have hb : ∀ᶠ s in 𝓝 a, g s-f s • G.axis ∈ ball (g a) G.radius :=
    hlim.eventually (ball_mem_nhds _ G.radius_pos)
  have hi : ∀ᶠ s in 𝓝 a, s ∈ Ioo (-P.a) P.R := isOpen_Ioo.mem_nhds ht
  have H : P.ShortHeight P.height P.heightLip :=
    ⟨P.heightLipschitz,fun _ _ => by rw [sub_self]; exact ⟨le_rfl,(half_pos P.lower_pos).le⟩⟩
  filter_upwards [hb,hi] with s hs hs'
  have hz : g s-f s • G.axis ∈ frontier (Ω : Set (E d)) :=
    frontier_of_boundaryResidual_zero G hs
      ((residual_shift G (g s) (f s)).trans (sub_self (f s)))
  rw [P.boundary_eq] at hz
  obtain ⟨q,hq,he⟩ := hz
  have hd := H.gap_dist hq hp s ⟨hs'.1.le,hs'.2.le⟩
  change |s-a| ≤ P.gapCost P.heightLip * dist (g s) (P.flow (q,P.height q)) at hd
  change P.flow (q,P.height q) = g s-f s • G.axis at he
  rw [he,dist_eq_norm,sub_sub_cancel,norm_smul,G.axis_unit,mul_one,Real.norm_eq_abs] at hd
  exact hd

end RitzPk.Completion.Public.FixedFlowHeight
