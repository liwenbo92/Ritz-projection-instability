import RitzPk.Completion.Geometry.ShrinkingBallMerging
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.ShrinkingBalls
open Set Metric
open Geometry.ShrinkingBalls
open scoped Classical BigOperators NNReal

variable {X ι : Type*} [PseudoMetricSpace X]

def cutoff (c : X) (r : ℝ) (x : X) : ℝ :=
  max 0 (min (2-dist x c/r) 1)

theorem cutoff_nonneg (c : X) (r : ℝ) (x : X) : 0 ≤ cutoff c r x :=
  le_max_left _ _

theorem cutoff_le_one (c : X) (r : ℝ) (x : X) : cutoff c r x ≤ 1 :=
  max_le (by norm_num) (min_le_right _ _)

theorem cutoff_one (c : X) {r : ℝ} (hr : 0 < r) {x : X}
    (hx : x ∈ closedBall c r) : cutoff c r x=1 := by
  have hd : dist x c/r ≤ 1 := (div_le_one hr).mpr hx
  unfold cutoff
  rw [min_eq_right (by linarith),max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem cutoff_zero (c : X) {r : ℝ} (hr : 0 < r) {x : X}
    (hx : 2*r ≤ dist x c) : cutoff c r x=0 := by
  have hd : 2 ≤ dist x c/r := (le_div_iff₀ hr).mpr hx
  exact max_eq_left ((min_le_left _ _).trans (by linarith))

theorem cutoff_lipschitz (c : X) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal r⁻¹) (cutoff c r) := by
  let clip : ℝ → ℝ := fun z => max 0 (min z 1)
  have hclip : LipschitzWith 1 clip :=
    (LipschitzWith.id.min_const (1 : ℝ)).const_max 0
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)]
  have hd : |dist x c-dist y c| ≤ dist x y := by
    simpa only [Real.dist_eq] using dist_dist_dist_le_left x y c
  calc
    dist (cutoff c r x) (cutoff c r y) ≤
        dist (2-dist x c/r) (2-dist y c/r) := by
      simpa only [NNReal.coe_one,one_mul,clip,cutoff] using
        hclip.dist_le_mul (2-dist x c/r) (2-dist y c/r)
    _ = |dist x c-dist y c|/r := by
      rw [Real.dist_eq,show (2-dist x c/r)-(2-dist y c/r)=
        -(dist x c-dist y c)/r by ring,abs_div,abs_neg,abs_of_pos hr]
    _ ≤ dist x y/r := div_le_div_of_nonneg_right hd hr.le
    _ = r⁻¹*dist x y := by ring

def correction (f : X → ℝ) (c : X) (r : ℝ) (x : X) : ℝ :=
  cutoff c r x*(f c-f x)

theorem correction_zero (f : X → ℝ) (c : X) {r : ℝ} (hr : 0 < r)
    {x : X} (hx : 2*r ≤ dist x c) : correction f c r x=0 := by
  rw [correction,cutoff_zero c hr hx,zero_mul]

theorem correction_norm_le {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (c : X) {r : ℝ} (hr : 0 < r) (x : X) :
    ‖correction f c r x‖ ≤ 2*r*(L : ℝ) := by
  by_cases hx : dist x c ≤ 2*r
  · have hχ : ‖cutoff c r x‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (cutoff_nonneg c r x)] using
        cutoff_le_one c r x
    have hfc : ‖f c-f x‖ ≤ 2*r*(L : ℝ) := by
      rw [← dist_eq_norm]
      calc
        dist (f c) (f x) ≤ (L : ℝ)*dist c x := hf.dist_le_mul c x
        _ ≤ (L : ℝ)*(2*r) := mul_le_mul_of_nonneg_left
          (by simpa only [dist_comm] using hx) L.coe_nonneg
        _ = _ := by ring
    exact (norm_mul _ _).trans_le
      ((mul_le_mul hχ hfc (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  · rw [correction_zero f c hr (le_of_lt (lt_of_not_ge hx)),norm_zero]
    positivity

/-- Each individual correction has a radius-independent Lipschitz
constant. The product is estimated at an endpoint inside its support;
if both endpoints are outside, the correction vanishes at both. -/
theorem correction_lipschitz {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (c : X) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (3*L) (correction f c r) := by
  have hlocal (x y : X) (hx : dist x c ≤ 2*r) :
      dist (correction f c r x) (correction f c r y) ≤ 3*(L : ℝ)*dist x y := by
    have hχ : ‖cutoff c r x-cutoff c r y‖ ≤ r⁻¹*dist x y := by
      simpa only [dist_eq_norm,Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)] using
        (cutoff_lipschitz c hr).dist_le_mul x y
    have hχy : ‖cutoff c r y‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (cutoff_nonneg c r y)] using
        cutoff_le_one c r y
    have hfc : ‖f c-f x‖ ≤ 2*r*(L : ℝ) := by
      rw [← dist_eq_norm]
      calc
        _ ≤ (L : ℝ)*dist c x := hf.dist_le_mul c x
        _ ≤ (L : ℝ)*(2*r) := mul_le_mul_of_nonneg_left
          (by simpa only [dist_comm] using hx) L.coe_nonneg
        _ = _ := by ring
    have hfy : ‖f y-f x‖ ≤ (L : ℝ)*dist x y := by
      simpa only [dist_eq_norm,dist_comm y x] using hf.dist_le_mul y x
    rw [dist_eq_norm]
    calc
      ‖correction f c r x-correction f c r y‖ =
          ‖(cutoff c r x-cutoff c r y)*(f c-f x)+
            cutoff c r y*(f y-f x)‖ := by congr 1; unfold correction; ring
      _ ≤ ‖cutoff c r x-cutoff c r y‖*‖f c-f x‖+
          ‖cutoff c r y‖*‖f y-f x‖ := by
        simpa only [norm_mul] using norm_add_le
          ((cutoff c r x-cutoff c r y)*(f c-f x)) (cutoff c r y*(f y-f x))
      _ ≤ (r⁻¹*dist x y)*(2*r*(L : ℝ))+1*((L : ℝ)*dist x y) :=
        add_le_add (mul_le_mul hχ hfc (norm_nonneg _) (by positivity))
          (mul_le_mul hχy hfy (norm_nonneg _) (by norm_num))
      _ = 3*(L : ℝ)*dist x y := by field_simp [ne_of_gt hr]; ring
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (correction f c r x) (correction f c r y) ≤ 3*(L : ℝ)*dist x y
  by_cases hx : dist x c ≤ 2*r
  · exact hlocal x y hx
  · by_cases hy : dist y c ≤ 2*r
    · calc
        _ = dist (correction f c r y) (correction f c r x) := dist_comm _ _
        _ ≤ 3*(L : ℝ)*dist y x := hlocal y x hy
        _ = _ := by rw [dist_comm y x]
    · rw [correction_zero f c hr (le_of_lt (lt_of_not_ge hx)),
        correction_zero f c hr (le_of_lt (lt_of_not_ge hy)),dist_self]
      positivity

def flatten (s : Finset ι) (c : ι → X) (r : ι → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  f x+∑ a ∈ s, correction f (c a) (r a) x

theorem flatten_lipschitz (s : Finset ι) (c : ι → X) (r : ι → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith ((1+3*(s.card : ℝ≥0))*L) (flatten s c r f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have he : flatten s c r f x-flatten s c r f y =
      (f x-f y)+∑ a ∈ s, (correction f (c a) (r a) x-correction f (c a) (r a) y) := by
    simp only [flatten,Finset.sum_sub_distrib]
    ring
  rw [he]
  calc
    _ ≤ ‖f x-f y‖+∑ a ∈ s,
        ‖correction f (c a) (r a) x-correction f (c a) (r a) y‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ (L : ℝ)*dist x y+∑ _a ∈ s, 3*(L : ℝ)*dist x y := by
      apply add_le_add
      · simpa only [dist_eq_norm] using hf.dist_le_mul x y
      · apply Finset.sum_le_sum
        intro a ha
        simpa [dist_eq_norm] using
          (correction_lipschitz hf (c a) (hr a ha)).dist_le_mul x y
    _ = _ := by
      push_cast
      simp only [Finset.sum_const,nsmul_eq_mul]
      ring

theorem flatten_value_error (s : Finset ι) (c : ι → X) (r : ι → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) {A : ℝ} (hA : ∀ a ∈ s, r a ≤ A)
    {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (x : X) :
    ‖flatten s c r f x-f x‖ ≤ 2*(s.card : ℝ)*(L : ℝ)*A := by
  have he : flatten s c r f x-f x=∑ a ∈ s, correction f (c a) (r a) x := by
    simp only [flatten,add_sub_cancel_left]
  rw [he]
  calc
    _ ≤ ∑ a ∈ s, ‖correction f (c a) (r a) x‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, 2*A*(L : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      exact (correction_norm_le hf (c a) (hr a ha) x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA a ha) (by norm_num)) L.coe_nonneg)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

theorem flatten_eq_of_far (s : Finset ι) (c : ι → X) (r : ι → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) (f : X → ℝ) {x : X}
    (hfar : ∀ a ∈ s, 2*r a ≤ dist x (c a)) : flatten s c r f x=f x := by
  have hz : ∑ a ∈ s, correction f (c a) (r a) x=0 :=
    Finset.sum_eq_zero (fun a ha => correction_zero f (c a) (hr a ha) (hfar a ha))
  simp only [flatten,hz,add_zero]

/-- The entire inner ball is constant, including its boundary. No
vertex-only replacement or exceptional subcell assertion is used. -/
theorem flatten_on_inner_ball (s : Finset ι) (c : ι → X) (r : ι → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) (hsep : DoubledSeparated s c r) (f : X → ℝ)
    {a : ι} (ha : a ∈ s) : EqOn (flatten s c r f) (fun _ => f (c a))
      (closedBall (c a) (r a)) := by
  intro x hx
  have hxdouble : x ∈ closedBall (c a) (2*r a) := by
    change dist x (c a) ≤ _
    have h := hr a ha
    have h' : dist x (c a) ≤ r a := hx
    linarith
  have hsum : (∑ b ∈ s, correction f (c b) (r b) x)=correction f (c a) (r a) x := by
    apply Finset.sum_eq_single a
    · intro b hb hba
      have hnot : x ∉ closedBall (c b) (2*r b) := fun hxb =>
        Set.disjoint_left.mp (hsep a ha b hb (Ne.symm hba)) hxdouble hxb
      exact correction_zero f (c b) (hr b hb) (le_of_lt (lt_of_not_ge hnot))
    · exact fun h => (h ha).elim
  unfold flatten
  rw [hsum]
  simp only [correction,cutoff_one (c a) (hr a ha) hx,one_mul]
  ring

/-- Remote centres do not create remote support: a nonzero plateau
value requires a nonzero value of the original function at that centre. -/
theorem flatten_tsupport_subset (s : Finset ι) (c : ι → X) (r : ι → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ a ∈ s, r a ≤ A) (f : X → ℝ) :
    tsupport (flatten s c r f) ⊆ cthickening (2*A) (tsupport f) := by
  classical
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  by_contra hxout
  have hfx : f x=0 := by
    by_contra h
    exact hxout (mem_cthickening_of_dist_le x x (2*A) (tsupport f)
      (subset_closure h) (by simpa only [dist_self] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA0))
  have hz (a : ι) (ha : a ∈ s) : correction f (c a) (r a) x=0 := by
    by_cases hca : f (c a)=0
    · simp only [correction,hca,hfx,sub_self,mul_zero]
    · have hfar : 2*r a ≤ dist x (c a) := by
        by_contra h
        have hd : dist x (c a) ≤ 2*A :=
          (le_of_lt (lt_of_not_ge h)).trans
            (mul_le_mul_of_nonneg_left (hA a ha) (by norm_num))
        exact hxout (mem_cthickening_of_dist_le x (c a) (2*A) (tsupport f)
          (subset_closure hca) hd)
      exact correction_zero f (c a) (hr a ha) hfar
  apply hx
  simp only [flatten,hfx,Finset.sum_eq_zero hz,zero_add]

/-- A nonzero flattened nodal value transports support across a whole
physical cell. This direct distance statement avoids any assumption
that the moving ball centres lie in the fixed compact set. -/
theorem flatten_nonzero_near_support (s : Finset ι) (c : ι → X) (r : ι → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) {A H δ : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ a ∈ s, r a ≤ A) (hδ : H+2*A ≤ δ) (f : X → ℝ)
    {x v : X} (hv : flatten s c r f v ≠ 0) (hxv : dist x v ≤ H) :
    x ∈ cthickening δ (tsupport f) := by
  classical
  by_contra hxout
  have hfv : f v=0 := by
    by_contra h
    exact hxout (mem_cthickening_of_dist_le x v δ (tsupport f)
      (subset_closure h) (hxv.trans (by linarith)))
  have hz (a : ι) (ha : a ∈ s) : correction f (c a) (r a) v=0 := by
    by_cases hca : f (c a)=0
    · simp only [correction,hca,hfv,sub_self,mul_zero]
    · have hfar : 2*r a ≤ dist v (c a) := by
        by_contra h
        have hvca : dist v (c a) ≤ 2*A :=
          (le_of_lt (lt_of_not_ge h)).trans
            (mul_le_mul_of_nonneg_left (hA a ha) (by norm_num))
        have hxca : dist x (c a) ≤ δ :=
          (dist_triangle x v (c a)).trans ((add_le_add hxv hvca).trans hδ)
        exact hxout (mem_cthickening_of_dist_le x (c a) δ (tsupport f)
          (subset_closure hca) hxca)
      exact correction_zero f (c a) (hr a ha) hfar
  apply hv
  simp only [flatten,hfv,Finset.sum_eq_zero hz,zero_add]

end RitzPk.Completion.ShrinkingBalls
