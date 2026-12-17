import RitzPk.Completion.Geometry.HigherImplicit
import RitzPk.Completion.Geometry.GaugeHeight
import RitzPk.Completion.Public.FlowHeightC1
import RitzPk.Completion.Core.PolynomialGeometry

/-!
# Signed hitting time from a whole open band

The base x need not be on the smooth level. The rough gauge locates the
unique hit. For differentiating the time, use the graph at the actual
endpoint. The selected time has no dependence on a chart or an exponent.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open RitzPk.Completion.Public.FixedFlowHeight
open scoped NNReal Topology Classical

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)
  {x : E d}

def active : Set (E d) := {y | |A.f y| < A.c*B.T}

theorem active_open : IsOpen B.active := isOpen_lt A.lip.continuous.abs continuous_const

theorem active_near (hx : x ∈ B.active) : |A.f x| ≤ A.r := by
  have h : |A.f x| < A.c*B.T := hx
  linarith only [h,B.short,B.allowance,B.travel,A.r_pos]

theorem active_hit (hx : x ∈ B.active) :
    ∃ t : ℝ, |t| < B.T ∧ A.f (A.ray x t) = 0 := by
  have he := B.active_near hx
  have ht := B.time_pos
  have hz : |(0:ℝ)| ≤ 2*B.T := by rw [abs_zero]; linarith
  have hp : |B.T| ≤ 2*B.T := by rw [abs_of_pos ht]; linarith
  have hn : |-B.T| ≤ 2*B.T := by rwa [abs_neg]
  have h₁ := B.rise_f he hn hz (neg_nonpos.mpr ht.le)
  have h₂ := B.rise_f he hz hp ht.le
  rw [A.ray_zero] at h₁ h₂
  obtain ⟨hm,hp'⟩ := abs_lt.mp (show |A.f x| < A.c*B.T from hx)
  have hl : A.f (A.ray x (-B.T)) < 0 := by linarith only [h₁,hp']
  have hr : 0 < A.f (A.ray x B.T) := by linarith only [h₂,hm]
  have hc := A.lip.continuous.comp (A.ray_continuous x)
  obtain ⟨t,ht',he'⟩ := intermediate_value_Icc (neg_le_self ht.le) hc.continuousOn
    (show (0:ℝ) ∈ Icc (A.f (A.ray x (-B.T))) (A.f (A.ray x B.T)) from ⟨hl.le,hr.le⟩)
  change A.f (A.ray x t) = 0 at he'
  refine ⟨t,abs_lt.mpr ⟨ht'.1.lt_of_ne ?_,ht'.2.lt_of_ne ?_⟩,he'⟩
  · rintro rfl
    exact hl.ne he'
  · intro h
    rw [h] at he'
    exact hr.ne' he'

def hit (x : E d) : ℝ :=
  if h : x ∈ B.active then (B.active_hit h).choose else 0

theorem hit_spec (hx : x ∈ B.active) :
    |B.hit x| < B.T ∧ A.f (A.ray x (B.hit x)) = 0 := by
  rw [hit,dif_pos hx]
  exact (B.active_hit hx).choose_spec

theorem hit_sign (hx : x ∈ B.active) {s : ℝ} (hs : |s| ≤ B.T) :
    (A.f (A.ray x s) < 0 ↔ s < B.hit x) ∧
    (A.f (A.ray x s) = 0 ↔ s = B.hit x) :=
  B.ray_sign_near (B.active_near hx) (B.hit_spec hx).1.le (B.hit_spec hx).2 s hs

theorem hit_base (hx : x ∈ B.active) :
    (A.f x < 0 ↔ 0 < B.hit x) ∧ (A.f x = 0 ↔ 0 = B.hit x) := by
  simpa only [A.ray_zero] using B.hit_sign hx (s := 0) (by rw [abs_zero]; exact B.time_pos.le)

theorem hit_size (hx : x ∈ B.active) : |A.f x| ≤ 2 * (|B.hit x| * A.L) := by
  have h := A.lip.dist_le_mul (A.ray x (B.hit x)) x
  rw [Real.dist_eq,(B.hit_spec hx).2,zero_sub,abs_neg,NNReal.coe_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (A.ray_dist x _) (by norm_num))

theorem hit_gap (hx : x ∈ B.active) {s : ℝ} (hs : |s| ≤ B.T) :
    A.c * |s-B.hit x| ≤ |A.f (A.ray x s)| := by
  have h : B.T ≤ 2*B.T := by linarith [B.time_pos]
  obtain ⟨ht,he⟩ := B.hit_spec hx
  rcases le_total (B.hit x) s with hle|hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hu := B.rise_f (B.active_near hx) (ht.le.trans h) (hs.trans h) hle
    rw [he,sub_zero] at hu
    exact hu.trans (le_abs_self _)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hu := B.rise_f (B.active_near hx) (hs.trans h) (ht.le.trans h) hle
    rw [he,zero_sub] at hu
    exact hu.trans (neg_le_abs _)

private theorem residual_control {z : E d} (G : BoundaryGraph (Ω : Set (E d)) z)
    (hG : ContDiffOn ℝ 1 G.height (ball 0 G.radius)) :
    ∀ᶠ y in 𝓝 z, |A.f y| ≤ 2 * |boundaryResidual G y| := by
  have hc := ((boundaryResidual_regular G hG).contDiffAt
    (ball_mem_nhds z G.radius_pos)).continuousAt
  let p := fun y => y - boundaryResidual G y • G.axis
  have hp : ContinuousAt p z := continuousAt_id.sub (hc.smul continuousAt_const)
  have he : p z = z := by simp [p,boundaryResidual_center]
  filter_upwards [hp.eventually (show ∀ᶠ w in 𝓝 (p z), w ∈ ball z G.radius by
    rw [he]; exact ball_mem_nhds z G.radius_pos)] with y hy
  have hpy := (A.edge (p y)).mp (frontier_of_boundaryResidual_zero G hy
    (by unfold p; rw [residual_shift,sub_self]))
  have h := A.lip.dist_le_mul y (p y)
  rw [Real.dist_eq,hpy,sub_zero,NNReal.coe_ofNat,dist_eq_norm] at h
  simpa only [p,sub_sub_cancel,norm_smul,Real.norm_eq_abs,G.axis_unit,mul_one] using h

theorem hit_transverse (hx : x ∈ B.active)
    (G : BoundaryGraph (Ω : Set (E d)) (A.ray x (B.hit x)))
    (hG : ContDiffOn ℝ 1 G.height (ball 0 G.radius)) :
    deriv (fun s => boundaryResidual G (A.ray x s)) (B.hit x) ≠ 0 := by
  have hline : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s : ℝ => (x,s)) := contDiff_const.prodMk contDiff_id
  have hr : ContDiff ℝ 1 (A.ray x) := (A.ray_smooth.comp hline).of_le (by simp)
  have hc := (boundaryResidual_regular G hG).contDiffAt (ball_mem_nhds _ G.radius_pos)
  apply slope_ne_zero (div_pos (by norm_num : (0:ℝ) < 2) A.c_pos)
    ((hc.differentiableAt one_ne_zero).comp _ (hr.differentiable one_ne_zero _))
    (boundaryResidual_center G)
  have ht : ∀ᶠ s in 𝓝 (B.hit x), |s| < B.T :=
    continuous_abs.continuousAt.eventually (Iio_mem_nhds (B.hit_spec hx).1)
  filter_upwards [ht,(A.ray_continuous x).continuousAt.eventually
    (residual_control (A := A) G hG)] with s hs hy
  rw [div_mul_eq_mul_div,le_div_iff₀ A.c_pos,mul_comm]
  exact (B.hit_gap hx hs.le).trans hy

def equation {z : E d} (G : BoundaryGraph (Ω : Set (E d)) z) (w : E d × ℝ) :=
  boundaryResidual G (A.ray w.1 w.2)

theorem equation_regular (hx : x ∈ B.active)
    (G : BoundaryGraph (Ω : Set (E d)) (A.ray x (B.hit x)))
    (hG : ContDiffOn ℝ q G.height (ball 0 G.radius)) :
    ContDiffAt ℝ q (equation (A := A) G) (x,B.hit x) := by
  let z := A.ray x (B.hit x)
  let T := ContinuousLinearMap.id ℝ (E d) - (innerSL ℝ G.axis).smulRight G.axis
  have hw : ContDiff ℝ q (fun w : E d × ℝ => A.ray w.1 w.2 - z) :=
    (A.ray_smooth.sub contDiff_const).of_le
      (WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤))
  have hm : ball (0 : E d) G.radius ∈ 𝓝 (T (z-z)) := by
    rw [sub_self,map_zero]
    exact ball_mem_nhds _ G.radius_pos
  have hc : ContDiffAt ℝ q G.height (T ((A.ray x (B.hit x))-z)) := hG.contDiffAt hm
  exact ((innerSL ℝ G.axis).contDiff.comp hw).contDiffAt.sub
    (hc.comp (x,B.hit x) (T.contDiff.comp hw).contDiffAt)

theorem equation_holder {α : ℝ} (ha : 0 < α) (hb : α ≤ 1)
    (G : BoundaryGraph (Ω : Set (E d)) (A.ray x (B.hit x)))
    (hG : ContDiffOn ℝ q G.height (ball 0 G.radius))
    (hH : TopDerivativeHolder q α G.height (ball 0 G.radius)) :
    HigherHolder q α (equation (A := A) G) (x,B.hit x) := by
  let z := A.ray x (B.hit x)
  let T := ContinuousLinearMap.id ℝ (E d) - (innerSL ℝ G.axis).smulRight G.axis
  let w := fun u : E d × ℝ => A.ray u.1 u.2 - z
  let p := (x,B.hit x)
  have hw : ContDiff ℝ (↑(q+1 : ℕ)) w := (A.ray_smooth.sub contDiff_const).of_le
    (WithTop.coe_le_coe.mpr (le_top : ((q+1 : ℕ) : ℕ∞) ≤ ⊤))
  have hn := HigherHolder.extra (n := q) ha hb
    (((innerSL ℝ G.axis).contDiff.comp hw).contDiffAt (x := p))
  have hm : ball (0 : E d) G.radius ∈ 𝓝 (T (w p)) := by
    change ball (0 : E d) G.radius ∈ 𝓝 (T (z-z))
    rw [sub_self,map_zero]
    exact ball_mem_nhds _ G.radius_pos
  obtain ⟨C,hC,hpair⟩ := hH
  have htop : HigherHolder q α G.height (T (w p)) :=
    ⟨hG.contDiffAt hm,C,hC,_,hm,hpair⟩
  have hh := htop.pre (f := T ∘ w) (T.contDiff.comp hw).contDiffAt ha hb
  have hs : ContDiff ℝ (↑(q+1 : ℕ)) (fun a : ℝ × ℝ => a.1-a.2) :=
    contDiff_fst.sub contDiff_snd
  exact (hn.pair hh ha hb).post hs.contDiffAt ha hb

theorem hit_regular (hq : 1 ≤ q) (hx : x ∈ B.active)
    (G : BoundaryGraph (Ω : Set (E d)) (A.ray x (B.hit x)))
    (hG : ContDiffOn ℝ q G.height (ball 0 G.radius)) :
    ContDiffAt ℝ q B.hit x ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 → TopDerivativeHolder q α G.height (ball 0 G.radius) →
        HigherHolder q α B.hit x := by
  let F := equation (A := A) G
  have hd : deriv (fun s => F (x,s)) (B.hit x) ≠ 0 :=
    B.hit_transverse hx G (hG.of_le (by exact_mod_cast hq))
  have ht := B.equation_regular hx G hG
  have hq' : (q : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  obtain ⟨g,hg,he,hzero,_⟩ := scalar_implicit_graph_of_order hq' F x (B.hit x) ht
    (boundaryResidual_center G) hd
  have hr : ContinuousAt (fun y => A.ray y (g y)) x :=
    A.ray_smooth.continuous.continuousAt.comp (continuousAt_id.prodMk hg.continuousAt)
  have hball : ∀ᶠ y in 𝓝 x, A.ray y (g y) ∈ ball (A.ray x (B.hit x)) G.radius :=
    hr.eventually (by dsimp only; rw [he]; exact ball_mem_nhds _ G.radius_pos)
  have htime : ∀ᶠ y in 𝓝 x, |g y| < B.T :=
    hg.continuousAt.abs.eventually (Iio_mem_nhds (show |g x| < B.T by
      rw [he]; exact (B.hit_spec hx).1))
  have heq : B.hit =ᶠ[𝓝 x] g := by
    filter_upwards [B.active_open.mem_nhds hx,hball,htime,hzero] with y hy hy' hty hz
    exact ((B.hit_sign hy hty.le).2.mp ((A.edge _).mp
      (frontier_of_boundaryResidual_zero G hy' hz))).symm
  refine ⟨hg.congr_of_eventuallyEq heq,?_⟩
  intro α ha hb hH
  exact (implicit_higherHolder hq ha hb (B.equation_holder ha hb G hG hH)
    hd hg he hzero).congr heq

end RitzPk.Completion.Geometry.P18.GaugeLevel
