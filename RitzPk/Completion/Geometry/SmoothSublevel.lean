import RitzPk.Completion.Geometry.RoughGauge
import RitzPk.Completion.Geometry.ScalarImplicit
import RitzMain.Geometry.Coorientation
import Mathlib.Tactic

/-!
# One-sided smooth boundary of a strict sublevel

A frozen directional increase is only used locally at each zero. It
supplies transversality by the right slopes and selects the occupied
side of the graph by another finite increment. No uniform implicit
function radius, analytic extension or ambient global inverse is used.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.P18
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open scoped Topology ContDiff

variable {d : ℕ} {g : E d → ℝ} {z n : E d} {c r : ℝ}

/-- Rescale the step radius and the rate together when passing to the
unit axis required by the physical boundary graph. -/
private theorem unit_increment {v : E d} (hc : 0 < c) (hr : 0 < r)
    (h : ∀ y, dist y z < r → ∀ t : ℝ, 0 < t → t < r →
      c*t ≤ g (y + t • v) - g y) :
    ∃ n : E d, ‖n‖ = 1 ∧ ∃ b R : ℝ, 0 < b ∧ 0 < R ∧
      ∀ y, dist y z < R → ∀ t : ℝ, 0 < t → t < R →
        b*t ≤ g (y + t • n) - g y := by
  have hv : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro he
    have ht := h z (by simpa using hr) (r/2) (half_pos hr) (half_lt_self hr)
    rw [he,smul_zero,add_zero,sub_self] at ht
    exact (mul_pos hc (half_pos hr)).not_ge ht
  refine ⟨‖v‖⁻¹ • v,?_,c/‖v‖,min r (r*‖v‖),div_pos hc hv,lt_min hr (mul_pos hr hv),?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  · intro y hy t ht ht'
    have hs : t/‖v‖ < r := (div_lt_iff₀ hv).mpr (lt_min_iff.mp ht').2
    have hstep := h y (lt_min_iff.mp hy).1 _ (div_pos ht hv) hs
    rw [smul_smul,← div_eq_mul_inv]
    exact (show c / ‖v‖ * t = c * (t / ‖v‖) by ring).trans_le hstep

private theorem ray_lower (hg : DifferentiableAt ℝ g z) (hr : 0 < r)
    (h : ∀ y, dist y z < r → ∀ t : ℝ, 0 < t → t < r →
      c*t ≤ g (y + t • n) - g y) :
    c ≤ deriv (fun t : ℝ => g (z+t • n)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => z+t • n) n 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const n).const_add z
  have hD : HasDerivAt (fun t : ℝ => g (z+t • n)) (fderiv ℝ g z n) 0 := by
    simpa only [Function.comp_def] using!
      hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [hD.deriv]
  change fderiv ℝ g z n ∈ Ici c
  apply isClosed_Ici.mem_of_tendsto (directional_slope_tendsto hg.hasFDerivAt n)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r :=
    (show ∀ᶠ t : ℝ in 𝓝 0, t < r from Iio_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos,hsmall] with t ht ht'
  change c ≤ t⁻¹ * (g (z+t • n) - g z)
  rw [← div_eq_inv_mul,le_div_iff₀ ht]
  exact h z (by simpa using hr) t ht ht'

private theorem side_of_vertical_correction (hc : 0 < c)
    (h : ∀ y, dist y z < r → ∀ t : ℝ, 0 < t → t < r →
      c*t ≤ g (y + t • n) - g y)
    (x : E d) (δ : ℝ) (hx : dist x z < r) (hy : dist (x+δ • n) z < r)
    (hδ : |δ| < r) (he : g (x+δ • n) = 0) : g x < 0 ↔ 0 < δ := by
  constructor
  · intro hneg
    rcases lt_trichotomy δ 0 with hlt | hzero | hgt
    · have hs : -δ < r := (neg_le_abs δ).trans_lt hδ
      have hi := h _ hy _ (neg_pos.mpr hlt) hs
      rw [neg_smul,← sub_eq_add_neg,add_sub_cancel_right,he,sub_zero] at hi
      exact False.elim ((mul_pos hc (neg_pos.mpr hlt)).not_ge (hi.trans hneg.le))
    · rw [hzero,zero_smul,add_zero] at he
      exact False.elim (hneg.ne he)
    · exact hgt
  · intro ht
    have hi := h x hx δ ht ((le_abs_self δ).trans_lt hδ)
    rw [he] at hi
    exact sub_pos.mp ((mul_pos hc ht).trans_le hi)

/-- Turn a local graph of zeros into a ball on which the defining
inequality has the correct orientation. The starting point of the
increment depends on the sign of the correction. -/
private theorem side_near_graph (hc : 0 < c) (hr : 0 < r)
    (h : ∀ y, dist y z < r → ∀ t : ℝ, 0 < t → t < r →
      c*t ≤ g (y + t • n) - g y)
    (a : E d → ℝ) (ha : ContinuousAt a 0) (ha₀ : a 0 = 0)
    (he : ∀ᶠ p in 𝓝 (0 : E d), g (z+p+a p • n) = 0) :
    ∀ᶠ x in 𝓝 z, g x < 0 ↔ inner ℝ n (x-z) < a (tangentPart n (x-z)) := by
  let p := fun x => tangentPart n (x-z)
  let q := fun x => inner ℝ n (x-z)
  let δ := fun x => a (p x) - q x
  have hp : p z = 0 := by simp [p,tangentPart]
  have hq : q z = 0 := by simp [q]
  have hδ : δ z = 0 := by simp only [δ,hp,hq,ha₀,sub_zero]
  have hpc : Continuous p := (tangentPart_continuous n).comp (continuous_id.sub continuous_const)
  have hpt : Tendsto p (𝓝 z) (𝓝 0) := by rw [← hp]; exact hpc.tendsto z
  have hqc : Continuous q := continuous_const.inner (continuous_id.sub continuous_const)
  have hap : ContinuousAt a (p z) := by rw [hp]; exact ha
  have hδc : ContinuousAt δ z := (hap.comp (f := p) (x := z) hpc.continuousAt).sub hqc.continuousAt
  have hnear : ∀ᶠ x in 𝓝 z, |δ x| < r :=
    hδc.tendsto.abs.eventually (Iio_mem_nhds (by rw [hδ,abs_zero]; exact hr))
  have hY : ContinuousAt (fun x => x + δ x • n) z :=
    continuousAt_id.add (hδc.smul continuousAt_const)
  have hbase : z + δ z • n ∈ ball z r := by
    rw [hδ,zero_smul,add_zero]
    exact mem_ball_self hr
  have hclose : ∀ᶠ x in 𝓝 z, x+δ x • n ∈ ball z r :=
    hY.eventually (isOpen_ball.mem_nhds hbase)
  filter_upwards [ball_mem_nhds z hr,hclose,hnear,hpt.eventually he] with x hx hy ht he'
  have hpoint : x + δ x • n = z + p x + a (p x) • n := by
    have hp' : p x = (x-z) - q x • n := rfl
    rw [show δ x = a (p x) - q x from rfl,sub_smul]
    rw [show z + p x = x - q x • n from by rw [hp']; abel]
    abel
  exact (side_of_vertical_correction hc h x (δ x) (mem_ball.mp hx) (mem_ball.mp hy) ht
    (by rw [hpoint]; exact he')).trans sub_pos

/-- Each order gets a neighborhood at that order. An infinite-order
germ at a point alone would not give a fixed smooth neighborhood. -/
theorem smooth_sublevel {d : ℕ} (g : E d → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (h : ∀ z, g z = 0 → ∃ v : E d, ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
      ∀ y, dist y z < r → ∀ t : ℝ, 0 < t → t < r →
        c*t ≤ g (y + t • v) - g y) (m : ℕ) :
    HasOneSidedRegularBoundary {x | g x < 0} m := by
  intro z hz
  have ho : IsOpen {x | g x < 0} := isOpen_lt hg.continuous continuous_const
  rw [ho.frontier_eq] at hz
  have hle : g z ≤ 0 := closure_minimal
    (show {x | g x < 0} ⊆ {x | g x ≤ 0} from fun _ hx => (show g _ < 0 from hx).le)
    (isClosed_le hg.continuous continuous_const) hz.1
  have hzero : g z = 0 := le_antisymm hle (le_of_not_gt hz.2)
  obtain ⟨v,c,r,hc,hr,hinc⟩ := h z hzero
  obtain ⟨n,hn,b,R,hb,hR,hstep⟩ := unit_increment hc hr hinc
  have hfinite (k : ℕ) : (k : WithTop ℕ∞) < ↑(⊤ : ℕ∞) :=
    WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
  have hsmooth : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simpa using (hfinite 0).ne'
  let F : E d × ℝ → ℝ := fun w => g (z + w.1 + w.2 • n)
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F :=
    hg.comp ((contDiff_const.add (ContinuousLinearMap.fst ℝ (E d) ℝ).contDiff).add
      ((ContinuousLinearMap.snd ℝ (E d) ℝ).contDiff.smul contDiff_const))
  have hF₀ : F (0,0) = 0 := by simpa [F] using hzero
  have hd : deriv (fun t => F (0,t)) 0 ≠ 0 := by
    have hdiff : DifferentiableAt ℝ g z := hg.contDiffAt.differentiableAt hsmooth
    have hlow := ray_lower hdiff hR hstep
    simpa only [F,add_zero] using (hb.trans_le hlow).ne'
  obtain ⟨a,ha,ha₀,he,_⟩ := scalar_implicit_graph_of_order hsmooth F 0 0 hF.contDiffAt hF₀ hd
  obtain ⟨U,hU,hreg⟩ := ha.contDiffOn (hfinite m).le (fun heq => ((hfinite m).ne heq).elim)
  have hside := side_near_graph hb hR hstep a ha.continuousAt ha₀ he
  obtain ⟨ρ,hρ,hρU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s,hs,hside'⟩ := Metric.mem_nhds_iff.mp hside
  let G : BoundaryGraph {x | g x < 0} z := {
    radius := min ρ s
    radius_pos := lt_min hρ hs
    axis := n
    axis_unit := hn
    height := a
    height_zero := ha₀
    height_continuous := ha.continuousAt
    mem_iff := fun x hx => hside' (ball_subset_ball (min_le_right _ _) hx) }
  exact ⟨G,hreg.mono ((ball_subset_ball (min_le_left ρ s)).trans hρU)⟩

end RitzPk.Completion.Geometry.P18
