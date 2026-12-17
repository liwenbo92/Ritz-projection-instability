import V09Audit.Germ
import RitzPk.Completion.Geometry.TrueBoundaryLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.V09Audit
open RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology
variable {d q : ℕ} {α : Gauge} {x : E d} {t : ℝ} {F : E d × ℝ → ℝ} {g : E d → ℝ}

theorem implicit_jet (hq : 1 ≤ q)
    (hF : Jet q α F (x,t)) (hd : deriv (fun s => F (x,s)) t ≠ 0)
    (hg : ContDiffAt ℝ q g x) (he : g x = t) (hz : ∀ᶠ y in 𝓝 x, F (y,g y) = 0) :
    Jet q α g x := by
  subst t
  cases q with
  | zero => omega
  | succ n =>
    let p := fun y : E d => (y,g y)
    let H := ContinuousLinearMap.inl ℝ (E d) ℝ
    let v : E d × ℝ := (0,1)
    let R := fun L : (E d × ℝ) →L[ℝ] ℝ => (-(L v)⁻¹) • (L.comp H)
    have hp : ContDiffAt ℝ (↑(n+1 : ℕ)) p x := contDiffAt_id.prodMk hg
    obtain ⟨b,hb',hvert⟩ := implicit_vertical_bound (HigherHolder.low hF.1) hd
    have hn : fderiv ℝ F (p x) v ≠ 0 :=
      norm_pos_iff.mp (hb'.trans_le hvert.self_of_nhds.2)
    have hr : ContDiffAt ℝ (↑(n+1 : ℕ)) R (fderiv ℝ F (p x)) := by
      have heval : ContDiff ℝ (↑(n+1 : ℕ))
          (fun L : (E d × ℝ) →L[ℝ] ℝ => L v) :=
        contDiff_id.clm_apply contDiff_const
      have hrest : ContDiff ℝ (↑(n+1 : ℕ))
          (fun L : (E d × ℝ) →L[ℝ] ℝ => L.comp H) :=
        contDiff_id.clm_comp contDiff_const
      exact (heval.contDiffAt.inv hn).neg.smul hrest.contDiffAt
    refine Jet.step.mpr ⟨hg,?_⟩
    have hu := ((Jet.step.mp hF).2.pre (f := p) hp).post (g := R) hr
    apply hu.congr
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ interior {z | F (z,g z) = 0} :=
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hz)
    filter_upwards [hp.continuousAt.eventually hvert,HigherHolder.diff hg,
      hnear] with y hy hy' hmem
    have hey : ∀ᶠ z in 𝓝 y, F (z,g z) = 0 := mem_interior_iff_mem_nhds.mp hmem
    let L := fderiv ℝ F (p y)
    have hL : L v ≠ 0 := norm_pos_iff.mp (hb'.trans_le hy.2)
    apply ContinuousLinearMap.ext
    intro w
    have hh : H w + (fderiv ℝ g y w) • v = (w,fderiv ℝ g y w) := by
      ext <;> simp [H,v]
    have hs : L (H w) + fderiv ℝ g y w * L v = 0 := by
      rw [← smul_eq_mul,← map_smul,← map_add,hh]
      exact implicit_tangent_zero hy.1 hy' hey w
    change fderiv ℝ g y w = (-(L v)⁻¹) * L (H w)
    field_simp
    linarith

end RitzPk.V09Audit
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open RitzPk.Completion.Public.FixedFlowHeight RitzPk.V09Audit
open scoped NNReal Topology Classical
variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)
  {x : E d} {α : Gauge}

def AtlasBound (Ω : TopologicalSpace.Opens (E d)) (q : ℕ) (α : Gauge) : Prop :=
  ∀ z ∈ frontier (Ω : Set (E d)), ∃ G : BoundaryGraph (Ω : Set (E d)) z,
    ContDiffOn ℝ q G.height (ball 0 G.radius) ∧ Jet q α G.height 0

theorem equation_bound
    (G : BoundaryGraph (Ω : Set (E d)) (A.ray x (B.hit x)))
    (hH : Jet q α G.height 0) :
    Jet q α (equation (A := A) G) (x,B.hit x) := by
  let z := A.ray x (B.hit x)
  let T := ContinuousLinearMap.id ℝ (E d) - (innerSL ℝ G.axis).smulRight G.axis
  let w := fun u : E d × ℝ => A.ray u.1 u.2 - z
  let p := (x,B.hit x)
  have hw : ContDiff ℝ (↑(q+1 : ℕ)) w := (A.ray_smooth.sub contDiff_const).of_le
    (WithTop.coe_le_coe.mpr (le_top : ((q+1 : ℕ) : ℕ∞) ≤ ⊤))
  have hn := Jet.extra (α := α) (n := q)
    (((innerSL ℝ G.axis).contDiff.comp hw).contDiffAt (x := p))
  have htop : Jet q α G.height (T (w p)) := by
    change Jet q α G.height (T (z-z))
    rwa [sub_self,map_zero]
  have hh := htop.pre (f := T ∘ w) (T.contDiff.comp hw).contDiffAt
  have hs : ContDiff ℝ (↑(q+1 : ℕ)) (fun a : ℝ × ℝ => a.1-a.2) :=
    contDiff_fst.sub contDiff_snd
  exact (hn.pair hh).post hs.contDiffAt

theorem hit_bound (hq : 1 ≤ q) (hx : x ∈ B.active)
    (G : BoundaryGraph (Ω : Set (E d)) (A.ray x (B.hit x)))
    (hG : ContDiffOn ℝ q G.height (ball 0 G.radius)) :
    Jet q α G.height 0 → Jet q α B.hit x := by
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
  intro hH
  exact (implicit_jet hq (B.equation_bound G hH)
    hd hg he hzero).congr heq

theorem level_bound (hq : 1 ≤ q)
    (hreg : AtlasBound Ω q α) (x : E d) : Jet q α B.level x := by
  have hg := Jet.smooth (α := α) (n := q) (B.smooth.contDiffAt (x := x))
  rcases B.active_or_outer x with hx|hx
  · obtain ⟨G,hG,hH⟩ := hreg _ ((A.edge _).mpr (B.hit_spec hx).2)
    have hh := B.hit_bound hq hx G hG hH
    have hw := Jet.smooth (α := α) (n := q) (B.weight_smooth.contDiffAt (x := x))
    have hc : ContDiff ℝ (↑(q+1 : ℕ)) (fun u : ℝ × ℝ × ℝ =>
        u.1 * (-u.2.1) + (1-u.1) * u.2.2) :=
      (contDiff_fst.mul ((contDiff_fst.comp contDiff_snd).neg)).add
        ((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
    exact (hw.pair (hh.pair hg)).post hc.contDiffAt
  · exact hg.congr hx

theorem extension_bound (hq : 1 ≤ q)
    (hreg : AtlasBound Ω q α) (a : E d →ᵃ[ℝ] ℝ) (x : E d) :
    Jet q α (B.extension a) x := by
  let H := fun p : E d × ℝ => A.ray p.1 (B.weight p.1 * (a p.1-p.2))
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) H :=
    A.ray_smooth.comp (contDiff_fst.prodMk ((B.weight_smooth.comp contDiff_fst).mul
      (((affine_smooth a).comp contDiff_fst).sub contDiff_snd)))
  have hi : Jet q α (id : E d → E d) x := Jet.smooth contDiffAt_id
  exact (hi.pair (B.level_bound hq hreg x)).post (g := H)
    ((hc.of_le (WithTop.coe_le_coe.mpr (le_top : ((q+1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt)

end RitzPk.Completion.Geometry.P18.GaugeLevel
end
