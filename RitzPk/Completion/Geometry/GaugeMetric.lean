import RitzPk.Completion.Geometry.GaugeLevel

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev Set Metric
open scoped NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

theorem absorb {c L e a b D : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hL : 1 ≤ L) (he : 0 ≤ e) (hs : 16*e*L ≤ c) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hu : a ≤ D + e*a + b*L) (hv : c*b ≤ 2*(D+e*a)) :
    max a b ≤ 6*L/c * D := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hcl : c ≤ L := hc₁.trans hL
  have hsmall : 16*e*c ≤ c :=
    (mul_le_mul_of_nonneg_left hcl (by positivity : 0 ≤ 16*e)).trans hs
  have hqa : c*a ≤ 6*L*D := by
    linarith only [mul_le_mul_of_nonneg_left hu hc.le,
      mul_le_mul_of_nonneg_left hv hl.le, mul_le_mul_of_nonneg_right hs ha,
      mul_le_mul_of_nonneg_right hsmall ha, mul_le_mul_of_nonneg_right hcl hD,
      mul_nonneg hc.le ha]
  have hqe : 16*e*a ≤ 6*D := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [mul_le_mul_of_nonneg_left hqa he,mul_le_mul_of_nonneg_right hs hD]
  have hqb : c*b ≤ 6*L*D := by
    linarith only [hv,hqe,mul_le_mul_of_nonneg_right hL hD,hD]
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm (max a b),mul_max_of_nonneg _ _ hc.le]
  exact max_le hqa hqb

variable (B : GaugeLevel A)

def tubeCost (A : RoughGauge Ω) : ℝ := 6*(A.L : ℝ)/A.c

theorem tubeCost_pos (A : RoughGauge Ω) : 0 < tubeCost A :=
  div_pos (mul_pos (by norm_num) A.L_pos) A.c_pos

theorem tubeCost_ge (A : RoughGauge Ω) : 2 + (A.L : ℝ) ≤ tubeCost A := by
  apply (le_div_iff₀ A.c_pos).mpr
  have hl := A.L_one
  linarith only [hl,mul_le_of_le_one_right (show 0 ≤ 2+(A.L:ℝ) by positivity) A.c_le]

/-- Compare both points at time t after translating one by the base
difference. This is the only space-dependent error in the lower bound. -/
theorem shift_error {t : ℝ} (ht : |t| ≤ B.T) (p q : E d) :
    dist (t • A.V p) (t • A.V q) ≤ B.T*A.L * dist p q := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul ht (by simpa only [dist_eq_norm] using A.vector_lip.norm_sub_le p q)
    (norm_nonneg _) B.time_pos.le

theorem tube_lower {p q : E d} (hp : B.g p = 0) (hq : B.g q = 0)
    {s t : ℝ} (hs : |s| ≤ B.T) (ht : |t| ≤ B.T) :
    max (dist p q) |s-t| ≤ tubeCost A * dist (A.ray p s) (A.ray q t) := by
  let D := dist (A.ray p s) (A.ray q t)
  let e := B.T*A.L
  have hst : |s-t| ≤ 2*B.T := by
    linarith only [abs_sub s t,hs,ht]
  have hclose : dist (A.ray p (s-t)) q ≤ D + e*dist p q := by
    have he : A.ray p (s-t) + t • A.V p = A.ray p s := by
      rw [A.ray_step p (s-t) s,show s-(s-t)=t by ring]
    rw [← dist_add_right (A.ray p (s-t)) q (t • A.V p), he]
    apply (dist_triangle _ (A.ray q t) _).trans
    refine add_le_add le_rfl ?_
    rw [RoughGauge.ray,dist_add_left,dist_comm]
    exact B.shift_error ht p q
  have hu : dist p q ≤ D + e*dist p q + |s-t| * A.L := by
    have hm := A.ray_dist p (s-t)
    rw [dist_comm] at hm
    exact (dist_triangle p (A.ray p (s-t)) q).trans
      ((add_le_add hm hclose).trans_eq (add_comm _ _))
  have hv : A.c * |s-t| ≤ 2 * (D + e*dist p q) := by
    refine (B.rise_from_zero hp hst).trans ?_
    refine (abs_le.mpr ?_ : |B.g (A.ray p (s-t))| ≤ 2 * dist (A.ray p (s-t)) q).trans
      (mul_le_mul_of_nonneg_left hclose (by norm_num))
    have h₁ := B.lip q (A.ray p (s-t))
    have h₂ := B.lip (A.ray p (s-t)) q
    rw [dist_comm q] at h₁
    constructor <;> linarith only [h₁,h₂,hq]
  have he : 0 ≤ e := mul_nonneg B.time_pos.le A.L_pos.le
  have hb : 16*e*A.L ≤ A.c := by unfold e; linarith only [B.inverse_budget]
  exact absorb A.c_pos A.c_le A.L_one he hb dist_nonneg dist_nonneg hu hv

theorem tube_upper (p q : E d) (s : ℝ) {t : ℝ} (ht : |t| ≤ B.T) :
    dist (A.ray p s) (A.ray q t) ≤ tubeCost A * max (dist p q) |s-t| := by
  let m := max (dist p q) |s-t|
  have hp : dist p q ≤ m := le_max_left _ _
  have ht' : |s-t| ≤ m := le_max_right _ _
  have hm : 0 ≤ m := dist_nonneg.trans hp
  have hx : dist (A.ray p t) (A.ray q t) ≤ 2*m := by
    refine (dist_triangle _ (q+t • A.V p) _).trans ?_
    rw [RoughGauge.ray,RoughGauge.ray,dist_add_right,dist_add_left]
    have hb := (B.shift_error ht p q).trans
      (mul_le_of_le_one_left dist_nonneg (B.tiny.trans (by norm_num)))
    linarith only [hb,hp]
  exact (dist_triangle _ (A.ray p t) _).trans
    ((add_le_add ((A.ray_dist_time p s t).trans
      (mul_le_mul_of_nonneg_right ht' A.L_pos.le)) hx).trans
      ((show m*A.L + 2*m = (2+(A.L:ℝ))*m by ring).trans_le
        (mul_le_mul_of_nonneg_right (tubeCost_ge A) hm)))

theorem tube_metric (x y : E d × ℝ)
    (hx : B.g x.1 = 0) (hs : x.2 ∈ Icc (-B.T) B.T)
    (hy : B.g y.1 = 0) (ht : y.2 ∈ Icc (-B.T) B.T) :
    dist x y / tubeCost A ≤ dist (A.ray x.1 x.2) (A.ray y.1 y.2) ∧
    dist (A.ray x.1 x.2) (A.ray y.1 y.2) ≤ tubeCost A * dist x y := by
  rw [Prod.dist_eq,Real.dist_eq,div_le_iff₀ (tubeCost_pos A),mul_comm _ (tubeCost A)]
  exact ⟨B.tube_lower hx hy (abs_le.mpr hs) (abs_le.mpr ht),
    B.tube_upper x.1 y.1 x.2 (abs_le.mpr ht)⟩

end RitzPk.Completion.Geometry.P18.GaugeLevel
