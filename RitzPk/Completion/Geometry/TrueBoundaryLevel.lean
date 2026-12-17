import RitzPk.Completion.Geometry.TrueBoundaryTime
import RitzPk.Completion.Geometry.GaugeCutoff
import RitzPk.Completion.Geometry.GaugeMetric

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open scoped Topology NNReal Classical

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)
  {x : E d} {α : ℝ}

def window : ContDiffBump (0 : ℝ) :=
  ⟨3*(A.c*B.T)/8,A.c*B.T/2,by have h := mul_pos A.c_pos B.time_pos; linarith,
    by linarith only [mul_pos A.c_pos B.time_pos]⟩

def weight (x : E d) := B.window (B.g x)
def level (x : E d) := B.weight x * (-B.hit x) + (1-B.weight x) * B.g x

theorem weight_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) B.weight :=
  B.window.contDiff.comp B.smooth

theorem weight_range (x : E d) : 0 ≤ B.weight x ∧ B.weight x ≤ 1 :=
  ⟨B.window.nonneg,B.window.le_one⟩

theorem weight_outer (hx : A.c*B.T/2 ≤ |B.g x|) : B.weight x = 0 := by
  apply B.window.zero_of_le_dist
  rwa [Real.dist_eq,sub_zero]

theorem weight_inner (hx : |B.g x| ≤ 3*(A.c*B.T)/8) : B.weight x = 1 := by
  apply B.window.one_of_mem_closedBall
  rwa [mem_closedBall,Real.dist_eq,sub_zero]

theorem active_or_outer (x : E d) :
    x ∈ B.active ∨ ∀ᶠ y in 𝓝 x, B.level y = B.g y := by
  have hc := mul_pos A.c_pos B.time_pos
  by_cases h : |B.g x| ≤ A.c*B.T/2
  · left
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    obtain ⟨hl,hu⟩ := B.offset x
    change |A.f x| < A.c*B.T
    exact abs_lt.mpr ⟨by linarith only [h₁,hu,hc],by linarith only [h₂,hl,hc]⟩
  right
  have he : ∀ᶠ y in 𝓝 x, A.c*B.T/2 < |B.g y| :=
    B.smooth.continuous.continuousAt.abs.eventually (Ioi_mem_nhds (lt_of_not_ge h))
  filter_upwards [he] with y hy
  simp only [level,B.weight_outer hy.le,zero_mul,sub_zero,one_mul,zero_add]

theorem level_regular (hq : 1 ≤ q) (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) q) :
    ContDiff ℝ q B.level := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have hq' : (q : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤)
  have hg := (B.smooth.of_le hq').contDiffAt (x := y)
  rcases B.active_or_outer y with hy|hy
  · obtain ⟨G,hG⟩ := hreg _ ((A.edge _).mpr (B.hit_spec hy).2)
    have hh := (B.hit_regular hq hy G hG).1
    have hw := (B.weight_smooth.of_le hq').contDiffAt (x := y)
    exact (hw.mul hh.neg).add ((contDiffAt_const.sub hw).mul hg)
  · exact hg.congr_of_eventuallyEq hy

theorem level_holder (hq : 1 ≤ q) (ha : 0 < α) (hb : α ≤ 1)
    (hreg : HasIntrinsicHolderBoundary Ω q α) (x : E d) : HigherHolder q α B.level x := by
  have hg := HigherHolder.smooth (n := q) ha hb (B.smooth.contDiffAt (x := x))
  rcases B.active_or_outer x with hx|hx
  · obtain ⟨G,hG,hH⟩ := hreg _ ((A.edge _).mpr (B.hit_spec hx).2)
    have hh := (B.hit_regular hq hx G hG).2 α ha hb hH
    have hw := HigherHolder.smooth (n := q) ha hb (B.weight_smooth.contDiffAt (x := x))
    have hc : ContDiff ℝ (↑(q+1 : ℕ)) (fun u : ℝ × ℝ × ℝ =>
        u.1 * (-u.2.1) + (1-u.1) * u.2.2) :=
      (contDiff_fst.mul ((contDiff_fst.comp contDiff_snd).neg)).add
        ((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
    exact (hw.pair (hh.pair hg ha hb) ha hb).post hc.contDiffAt ha hb
  · exact hg.congr hx

/-- This interval is strictly inside the true-time band. -/
theorem central (hx : |A.f x| ≤ A.c*B.T/8) :
    x ∈ B.active ∧ B.weight x = 1 ∧ B.level x = -B.hit x := by
  have hc := mul_pos A.c_pos B.time_pos
  have hx' : x ∈ B.active := hx.trans_lt (by linarith only [hc])
  have hw : B.weight x = 1 := by
    apply B.weight_inner
    obtain ⟨hu,hv⟩ := abs_le.mp hx
    obtain ⟨hm,hp⟩ := B.offset x
    apply abs_le.mpr
    constructor <;> linarith only [hu,hv,hm,hp,hc]
  exact ⟨hx',hw,by simp [level,hw]⟩

def margin := A.c*B.T/(16*(A.L:ℝ))

theorem margin_pos : 0 < B.margin :=
  div_pos (mul_pos A.c_pos B.time_pos) (mul_pos (by norm_num) A.L_pos)

theorem margin_small : 2 * (B.margin * A.L) = A.c*B.T/8 := by
  unfold margin
  have h := A.L_pos.ne'
  field_simp
  <;> ring

/-- Only the occupied side requires a quantitative margin, because the
scalar interpolation error is shifted upward. -/
theorem deep (hx : A.f x < -(A.c*B.T/8)) : B.level x < -B.margin := by
  have hc := mul_pos A.c_pos B.time_pos
  have hm : B.margin ≤ A.c*B.T/16 := by
    have h := le_mul_of_one_le_right B.margin_pos.le A.L_one
    linarith only [h,B.margin_small]
  have hl (hy : x ∈ B.active) : B.margin < B.hit x := by
    have hh := (B.hit_base hy).1.mp (by linarith only [hx,hc])
    have he := B.hit_size hy
    rw [abs_of_pos hh,abs_of_neg (show A.f x < 0 by linarith only [hx,hc])] at he
    apply lt_of_mul_lt_mul_right _ A.L_pos.le
    linarith only [he,hx,B.margin_small]
  by_cases h : |B.g x| ≤ 3*(A.c*B.T)/8
  · have hy : x ∈ B.active := by
      obtain ⟨hv,hw⟩ := abs_le.mp h
      change |A.f x| < A.c*B.T
      apply abs_lt.mpr
      constructor <;> linarith only [hv,hw,(B.offset x).2,hx,hc]
    simpa [level,B.weight_inner h] using neg_lt_neg (hl hy)
  have hg : B.g x < -B.margin := by
    by_contra! hn
    apply h
    apply abs_le.mpr
    constructor <;> linarith only [hx,hn,(B.offset x).2,hm,hc]
  rcases B.active_or_outer x with hy|hy
  · have w := B.weight_range x
    have hu := mul_le_mul_of_nonneg_left hg.le (sub_nonneg.mpr w.2)
    unfold level
    rcases w.1.eq_or_lt with hw|hw
    · simpa [← hw] using hg
    · linarith only [hu,mul_lt_mul_of_pos_left (neg_lt_neg (hl hy)) hw]
  · exact hy.self_of_nhds.trans_lt hg

theorem outside (hx : 0 ≤ A.f x) : 0 ≤ B.level x := by
  have hg : 0 ≤ B.g x := by linarith only [hx,(B.offset x).1,mul_pos A.c_pos B.time_pos]
  rcases B.active_or_outer x with hy|hy
  · have hh : B.hit x ≤ 0 := le_of_not_gt fun h => hx.not_gt ((B.hit_base hy).1.mpr h)
    obtain ⟨hw,hw'⟩ := B.weight_range x
    exact add_nonneg (mul_nonneg hw (neg_nonneg.mpr hh))
      (mul_nonneg (sub_nonneg.mpr hw') hg)
  · exact hg.trans_eq hy.self_of_nhds.symm

theorem corrected_sign {e : ℝ} (he : 0 ≤ e) (hm : e ≤ B.margin) (ht : e ≤ B.T) (x : E d) :
    A.f (A.ray x (B.weight x * e)) < 0 ↔ B.level x + e < 0 := by
  by_cases hx : |A.f x| ≤ A.c*B.T/8
  · obtain ⟨ha,hw,hh⟩ := B.central hx
    rw [hw,one_mul,hh,(B.hit_sign ha (by rwa [abs_of_nonneg he] : |e| ≤ B.T)).1]
    constructor <;> intro h <;> linarith only [h]
  obtain ⟨hw,hw'⟩ := B.weight_range x
  have hwe : |B.weight x * e| ≤ B.margin := by
    rw [abs_of_nonneg (mul_nonneg hw he)]
    exact (mul_le_of_le_one_left he hw').trans hm
  have h := A.lip.dist_le_mul (A.ray x (B.weight x * e)) x
  rw [Real.dist_eq,NNReal.coe_ofNat] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left ((A.ray_dist x _).trans
    (mul_le_mul_of_nonneg_right hwe A.L_pos.le)) (by norm_num))
  rw [B.margin_small] at hh
  have hsplit : A.c*B.T/8 < A.f x ∨ A.f x < -(A.c*B.T/8) := by
    by_contra! h
    exact hx (abs_le.mpr ⟨h.2,h.1⟩)
  rcases hsplit with hp|hn
  · have hg := B.outside (show 0 ≤ A.f x by linarith [mul_pos A.c_pos B.time_pos])
    exact iff_of_false (by intro hneg; linarith only [hp,(abs_le.mp hh).1,hneg])
      (add_nonneg hg he).not_gt
  · have hg := B.deep (show A.f x < -(A.c*B.T/8) by linarith only [hn])
    exact iff_of_true (by linarith only [hn,(abs_le.mp hh).2]) (by linarith only [hg,hm])

theorem level_sign (x : E d) : x ∈ (Ω : Set (E d)) ↔ B.level x < 0 := by
  apply (A.inside x).trans
  simpa only [mul_zero,A.ray_zero,add_zero] using
    B.corrected_sign (e := 0) le_rfl B.margin_pos.le B.time_pos.le x

end RitzPk.Completion.Geometry.P18.GaugeLevel
