import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace RitzPk.IntervalV5
open Set MeasureTheory

def chord (a b u v x : ℝ) := ((b-x)*u + (x-a)*v)/(b-a)

variable {a b x K : ℝ} {u g : ℝ → ℝ}

theorem upper (hab : a < b) (hx : x ∈ Icc a b)
    (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (g t) t)
    (hl : ∀ y ∈ Ioo a b, ∀ z ∈ Ioo a b, y ≤ z → g y - g z ≤ K*(z-y)) :
    u x - chord a b (u a) (u b) x ≤ K/2 * (x-a)*(b-x) := by
  let F := fun t => u t + K/2 * (t*t)
  have hf (t) (ht : t ∈ interior (Icc a b)) : HasDerivAt F (g t + K*t) t := by
    rw [interior_Icc] at ht
    have h := (hd t ht).add (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (K/2))
    rw [show g t + K*t = g t + K/2*(1*t+t*1) by ring]
    exact h
  have hconv : ConvexOn ℝ (Icc a b) F := by
    apply MonotoneOn.convexOn_of_deriv (f:=F) (convex_Icc a b)
      (hc.add (continuousOn_const.mul (continuousOn_id.mul continuousOn_id)))
      (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    intro y hy z hz hyz
    rw [(hf y hy).deriv,(hf z hz).deriv]
    rw [interior_Icc] at hy hz
    linarith [hl y hy z hz hyz]
  have h := sub_pos.mpr hab
  have hi := hconv.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    (div_nonneg (sub_nonneg.mpr hx.2) h.le) (div_nonneg (sub_nonneg.mpr hx.1) h.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at hi
  rw [show (b-x)/(b-a)*a + (x-a)/(b-a)*b = x by field_simp; ring] at hi
  unfold F at hi
  unfold chord
  field_simp at hi ⊢
  linarith

theorem sharp (hab : a < b) (hx : x ∈ Icc a b) (hk : 0 ≤ K)
    (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (g t) t)
    (hl : ∀ y ∈ Ioo a b, ∀ z ∈ Ioo a b, |g y - g z| ≤ K*|y-z|) :
    |u x - chord a b (u a) (u b) x| ≤ (b-a)^2*K/8 := by
  have hb : K/2 * (x-a)*(b-x) ≤ (b-a)^2*K/8 := by
    linarith [mul_nonneg hk (sq_nonneg (2*x-a-b))]
  apply abs_le.mpr
  constructor
  · have h := upper (K:=K) (g:=fun t => -g t) hab hx hc.neg (fun t ht => (hd t ht).neg)
      (fun y hy z hz hyz => by
        have h := hl y hy z hz
        rw [abs_of_nonpos (sub_nonpos.mpr hyz)] at h
        linarith [(abs_le.mp h).1])
    simp only [Pi.neg_apply,chord] at h ⊢
    rw [show ((b-x)* -u a + (x-a)* -u b)/(b-a) =
      -(((b-x)*u a + (x-a)*u b)/(b-a)) by ring] at h
    linarith
  · apply le_trans _ hb
    apply upper hab hx hc hd
    intro y hy z hz hyz
    have h := hl y hy z hz
    rw [abs_of_nonpos (sub_nonpos.mpr hyz)] at h
    linarith [(abs_le.mp h).2]

end RitzPk.IntervalV5
