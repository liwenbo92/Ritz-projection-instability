import RitzPk.TubeV9Metric
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

def extend (B : GaugeLevel A) (f : E d → ℝ → E d) (g : E d → E d) (x : E d) :=
  if h : x ∈ band B then f h.choose h.choose_spec.2.choose else g x

theorem evaluate (B : GaugeLevel A) (f : E d → ℝ → E d) (g : E d → E d)
    {p : E d} (hp : B.g p = 0) {t : ℝ} (ht : |t| ≤ B.T) :
    extend B f g (A.ray p t) = f p t := by
  have h : A.ray p t ∈ band B := ⟨p,hp,t,ht,rfl⟩
  rw [extend,dif_pos h]
  have a := B.tube_lower h.choose_spec.1 hp h.choose_spec.2.choose_spec.1 ht
  rw [← h.choose_spec.2.choose_spec.2,dist_self,mul_zero,max_le_iff] at a
  exact congrArg₂ f (dist_le_zero.mp a.1) (sub_eq_zero.mp (abs_nonpos_iff.mp a.2))

namespace Height
def lift := extend X.B (fun p s => X.A.ray p (Z.v p s)) id

theorem on_ray {p : E d} (hp : X.B.g p = 0) {t : ℝ} (ht : |t| ≤ X.B.T) :
    Z.lift (X.A.ray p t) = X.A.ray p (Z.v p t) :=
  evaluate X.B _ _ hp ht

theorem off {x : E d} (hx : x ∉ band X.B) : Z.lift x = x := by
  rw [lift,extend,dif_neg hx]; rfl

theorem onto : Function.Surjective Z.lift := by
  intro x
  by_cases hx : x ∈ band X.B
  · obtain ⟨p,hp,t,ht,rfl⟩ := hx
    have hc : Continuous (Z.v p) :=
      continuous_id.add (X.W.smooth.continuous.mul continuous_const)
    have hT := X.B.time_pos
    have hm : t ∈ Icc (Z.v p (-X.B.T)) (Z.v p X.B.T) := by
      rw [v,outside _ (by rw [abs_neg,abs_of_pos hT]; linarith),
        outside _ (by rw [abs_of_pos hT]; linarith)]
      exact abs_le.mp ht
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc (by linarith : -X.B.T ≤ X.B.T) hc.continuousOn hm
    exact ⟨X.A.ray p u,by rw [Z.on_ray hp (abs_le.mpr hu),he]⟩
  exact ⟨x,Z.off hx⟩

def loss (X : Base Ω) := X.B.T*X.A.L / (X.A.c*X.B.T/32)

theorem loss_nonneg (X : Base Ω) : 0 ≤ loss X :=
  div_nonneg (mul_nonneg X.B.time_pos.le X.A.L_pos.le)
    (div_nonneg (mul_nonneg X.A.c_pos.le X.B.time_pos.le) (by norm_num))

variable [NeZero d]

theorem cross {p x : E d} (hp : X.B.g p = 0) (hx : x ∉ band X.B) (s : ℝ) :
    dist (X.A.ray p (Z.v p s)) x ≤ (1+loss X)*dist (X.A.ray p s) x ∧
    dist (X.A.ray p s) x ≤ (1+loss X)*dist (X.A.ray p (Z.v p s)) x := by
  have hT := X.B.time_pos
  by_cases hs : X.B.T/2/2 ≤ |s|
  · rw [v,outside _ hs]
    exact ⟨le_mul_of_one_le_left dist_nonneg (by linarith [loss_nonneg X]),
      le_mul_of_one_le_left dist_nonneg (by linarith [loss_nonneg X])⟩
  have h := Z.move hp s
  have hw : |Z.v p s| ≤ 3*X.B.T/4 := by
    linarith [abs_sub_abs_le_abs_sub (Z.v p s) s]
  have a (u : ℝ) (hu : |u| ≤ 3*X.B.T/4) :
      dist (X.A.ray p (Z.v p s)) (X.A.ray p s) ≤ loss X * dist (X.A.ray p u) x := by
    apply (X.A.ray_dist_time p _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (gap X.B hp hu hx) (loss_nonneg X))
    rw [loss,div_mul_cancel₀ _ (ne_of_gt (div_pos (mul_pos X.A.c_pos hT) (by norm_num)))]
    exact mul_le_mul_of_nonneg_right (by linarith) X.A.L_pos.le
  constructor
  · linarith [a s (by linarith),dist_triangle (X.A.ray p (Z.v p s)) (X.A.ray p s) x]
  · linarith [a _ hw,dist_triangle (X.A.ray p s) (X.A.ray p (Z.v p s)) x,
      dist_comm (X.A.ray p s) (X.A.ray p (Z.v p s))]
end Height
end RitzPk.FitV9.Tube
end
