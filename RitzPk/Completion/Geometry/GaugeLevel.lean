import RitzPk.Completion.Geometry.GaugeMollification

/-!
# One inner level and a short straight cylinder
One time budget is chosen from the unsigned size, increment and
Lipschitz constants. The small normal offset is chosen after this
budget. No level selection by Sard's theorem is involved.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18
open RitzMain.Analysis.Sobolev Set Metric
open scoped NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The strict offset also records the sign on the whole ambient space. -/
structure GaugeLevel (A : RoughGauge Ω) where
  T : ℝ
  time_pos : 0 < T
  short : 8*T*A.L ≤ A.r
  inverse_budget : 16*T*A.L*A.L ≤ A.c
  g : E d → ℝ
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) g
  lip : ∀ x y, g x - g y ≤ 2 * dist x y
  offset : ∀ x, A.c*T/32 ≤ g x - A.f x ∧ g x - A.f x ≤ A.c*T/4
  increase : ∀ x, |A.f x| ≤ A.r → ∀ y, dist y x ≤ A.r/2 → ∀ t : ℝ, 0 ≤ t → t ≤ A.r →
    A.c*t ≤ g (y+t • A.V x) - g y

namespace RoughGauge
variable (A : RoughGauge Ω)
theorem L_pos : 0 < (A.L : ℝ) := zero_lt_one.trans_le A.L_one

theorem level_exists : Nonempty (GaugeLevel A) := by
  let L := (A.L : ℝ)
  have hl : 0 < L := A.L_pos
  have hr := A.r_pos
  have hc := A.c_pos
  let T := min (A.r/(8*L)) (A.c/(16*L*L))
  have ht : 0 < T := lt_min (by positivity) (by positivity)
  have h₁ : 8*T*L ≤ A.r := by
    rw [show 8*T*L = T*(8*L) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 8*L)).mp (min_le_left _ _)
  have h₂ : 16*T*L*L ≤ A.c := by
    rw [show 16*T*L*L = T*(16*L*L) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 16*L*L)).mp (min_le_right _ _)
  let e := A.c*T/64
  have he : 0 < e := by unfold e; positivity
  have ht' : T ≤ T*L := le_mul_of_one_le_right ht.le A.L_one
  have hct : A.c*T ≤ T := mul_le_of_le_one_left ht.le A.c_le
  let φ : ContDiffBump (0 : E d) := ⟨e/2,e,half_pos he,half_lt_self he⟩
  have hφ : φ.rOut ≤ A.r/2 := by
    change A.c*T/64 ≤ A.r/2
    linarith only [hct,ht',h₁,hr]
  refine ⟨⟨T,ht,h₁,h₂,fun x => A.avg φ x + 4*e,
    (A.avg_smooth φ).add contDiff_const,?_,?_,?_⟩⟩
  · intro x y
    rw [add_sub_add_right_eq_sub]
    exact A.avg_lip φ x y
  · intro x
    have h : |A.avg φ x - A.f x| ≤ 2*e := A.avg_close φ x
    obtain ⟨hm,hp⟩ := abs_le.mp h
    have heq : A.c*T = 64*e := by unfold e; ring
    constructor <;> linarith only [hm,hp,he,heq]
  · intro x hx y hy t ht hs
    rw [add_sub_add_right_eq_sub]
    exact A.avg_increase φ hφ x hx y hy t ht hs

/-- The vector is evaluated at the initial point, not the endpoint. -/
def ray (x : E d) (t : ℝ) := x + t • A.V x

theorem ray_zero (x : E d) : A.ray x 0 = x := by simp [ray]

theorem ray_step (x : E d) (s t : ℝ) :
    A.ray x t = A.ray x s + (t-s) • A.V x := by
  rw [ray,ray,sub_smul]
  abel

theorem ray_dist (x : E d) (t : ℝ) : dist (A.ray x t) x ≤ |t| * A.L := by
  rw [ray,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (A.size x) (abs_nonneg t)

theorem ray_dist_time (x : E d) (s t : ℝ) :
    dist (A.ray x s) (A.ray x t) ≤ |s-t| * A.L := by
  rw [A.ray_step x t s,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (A.size x) (abs_nonneg _)

theorem ray_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w : E d × ℝ => A.ray w.1 w.2) :=
  contDiff_fst.add (contDiff_snd.smul (A.smooth.comp contDiff_fst))

theorem ray_continuous (x : E d) : Continuous (A.ray x) :=
  continuous_const.add (continuous_id.smul continuous_const)

end RoughGauge

namespace GaugeLevel
variable {A : RoughGauge Ω} (B : GaugeLevel A)

theorem travel : B.T ≤ B.T*A.L := le_mul_of_one_le_right B.time_pos.le A.L_one

theorem tiny : B.T * A.L ≤ 1/16 := by
  have h := le_mul_of_one_le_right
    (mul_nonneg B.time_pos.le A.L_pos.le) A.L_one
  linarith only [h,B.inverse_budget,A.c_le]

theorem allowance : A.c*B.T ≤ B.T := mul_le_of_le_one_left B.time_pos.le A.c_le

theorem near_zero {x : E d} (hx : B.g x = 0) : |A.f x| ≤ A.r := by
  obtain ⟨hl,hu⟩ := B.offset x
  have hp := mul_pos A.c_pos B.time_pos
  exact abs_le.mpr (by constructor <;>
    linarith only [hl,hu,hx,B.short,B.travel,B.allowance,hp])

theorem move {s : ℝ} (hs : |s| ≤ 2*B.T) (p : E d) :
    dist (A.ray p s) p ≤ A.r/2 := by
  have h := (A.ray_dist p s).trans (mul_le_mul_of_nonneg_right hs A.L_pos.le)
  linarith only [h,B.short,A.r_pos]

theorem rise_f {p : E d} (hp : |A.f p| ≤ A.r)
    {s t : ℝ} (hs : |s| ≤ 2*B.T) (ht : |t| ≤ 2*B.T) (hst : s ≤ t) :
    A.c*(t-s) ≤ A.f (A.ray p t) - A.f (A.ray p s) := by
  have h : t-s ≤ A.r := by
    linarith only [(abs_le.mp hs).1,(abs_le.mp ht).2,B.travel,B.short,A.r_pos]
  rw [A.ray_step p s t]
  exact A.increase p hp _ ((B.move hs p).trans (half_le_self A.r_pos.le)) _
    (sub_nonneg.mpr hst) h

theorem rise_g {p : E d} (hp : |A.f p| ≤ A.r)
    {s t : ℝ} (hs : |s| ≤ 2*B.T) (ht : |t| ≤ 2*B.T) (hst : s ≤ t) :
    A.c*(t-s) ≤ B.g (A.ray p t) - B.g (A.ray p s) := by
  have h : t-s ≤ A.r := by
    linarith only [(abs_le.mp hs).1,(abs_le.mp ht).2,B.travel,B.short,A.r_pos]
  rw [A.ray_step p s t]
  exact B.increase p hp _ (B.move hs p) _ (sub_nonneg.mpr hst) h

theorem rise_from_zero {p : E d} (hp : B.g p = 0)
    {s : ℝ} (hs : |s| ≤ 2*B.T) :
    A.c * |s| ≤ |B.g (A.ray p s)| := by
  have hz : |(0:ℝ)| ≤ 2*B.T := by rw [abs_zero]; linarith [B.time_pos]
  rcases le_total 0 s with h | h
  · have h₁ := B.rise_g (B.near_zero hp) hz hs h
    rw [A.ray_zero,hp,sub_zero,sub_zero] at h₁
    rw [abs_of_nonneg h]
    exact h₁.trans (le_abs_self _)
  · have h₁ := B.rise_g (B.near_zero hp) hs hz h
    rw [A.ray_zero,hp,zero_sub,zero_sub] at h₁
    rw [abs_of_nonpos h]
    exact h₁.trans (neg_le_abs _)

end GaugeLevel
end RitzPk.Completion.Geometry.P18
