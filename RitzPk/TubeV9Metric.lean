import RitzPk.TubeV9Gap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable (X : Base Ω)

structure Height (K : ℝ≥0) where
  z : E d → ℝ
  lip : LipschitzOnWith K z {p | X.B.g p = 0}
  small : ∀ p, X.B.g p = 0 → |z p| ≤ X.B.T/2 ∧ (X.W.L : ℝ)*|z p| ≤ 1/2

variable {X} {K : ℝ≥0} (Z : Height X K)

namespace Height
def v (p : E d) := vertical X.W (Z.z p)

theorem mono {p : E d} (hp : X.B.g p = 0) : StrictMono (Z.v p) := by
  intro s t h
  have a := (slope X.W (Z.small p hp).2 h.le).1
  unfold v
  linarith

theorem move {p : E d} (hp : X.B.g p = 0) (s : ℝ) :
    |Z.v p s - s| ≤ X.B.T/2 := by
  rw [v,vertical,add_sub_cancel_left,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (X.W.range s)).trans (Z.small p hp).1

theorem stays {p : E d} (hp : X.B.g p = 0) {s : ℝ} (hs : |s| ≤ X.B.T) :
    |Z.v p s| ≤ X.B.T := by
  by_cases he : X.B.T/2/2 ≤ |s|
  · rwa [v,outside _ he]
  linarith [abs_sub_abs_le_abs_sub (Z.v p s) s,Z.move hp s,X.B.time_pos]

theorem times {p q : E d} (hp : X.B.g p = 0) (hq : X.B.g q = 0) (s t : ℝ) :
    |Z.v p s - Z.v q t| ≤ 2*|s-t| + 2*K*dist p q ∧
    |s-t| ≤ 2*|Z.v p s - Z.v q t| + 2*K*dist p q := by
  have a := Z.lip.dist_le_mul p hp q hq
  rw [Real.dist_eq] at a
  have b := mul_le_mul_of_nonneg_right (X.W.lip.dist_le_mul s t) (abs_nonneg (Z.z p))
  rw [Real.dist_eq,Real.dist_eq,← abs_mul,mul_right_comm] at b
  have c := b.trans (mul_le_mul_of_nonneg_right (Z.small p hp).2 (abs_nonneg _))
  have f := (mul_le_of_le_one_left (abs_nonneg _) (X.W.range t)).trans a
  rw [← abs_mul] at f
  have g := (abs_add_le ((X.W.χ s-X.W.χ t)*Z.z p) (X.W.χ t*(Z.z p-Z.z q))).trans
    (add_le_add c f)
  rw [show (X.W.χ s-X.W.χ t)*Z.z p + X.W.χ t*(Z.z p-Z.z q) =
      (Z.v p s - Z.v q t) - (s-t) by unfold v vertical; ring] at g
  have hh := abs_abs_sub_abs_le_abs_sub (Z.v p s - Z.v q t) (s-t)
  obtain ⟨l,u⟩ := abs_le.mp (hh.trans g)
  constructor <;> linarith [mul_nonneg K.coe_nonneg (dist_nonneg (x := p) (y := q)),abs_nonneg (s-t)]

def cost (X : Base Ω) (K : ℝ≥0) :=
  tubeCost X.A * ((2+2*(K:ℝ))*tubeCost X.A)

theorem compare {p q : E d} (hp : X.B.g p = 0) (hq : X.B.g q = 0)
    {s t u w : ℝ} (hs : |s| ≤ X.B.T) (ht : |t| ≤ X.B.T) (hw : |w| ≤ X.B.T)
    (h : |u-w| ≤ 2*|s-t| + 2*K*dist p q) :
    dist (X.A.ray p u) (X.A.ray q w) ≤ cost X K * dist (X.A.ray p s) (X.A.ray q t) := by
  have hl := X.B.tube_lower hp hq hs ht
  have hc := tubeCost_pos X.A
  rw [cost,mul_assoc,mul_assoc]
  apply (X.B.tube_upper p q u hw).trans
  apply mul_le_mul_of_nonneg_left _ hc.le
  obtain ⟨e,f⟩ := max_le_iff.mp hl
  have b := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*(K:ℝ) by positivity)
  apply max_le <;> linarith [mul_nonneg K.coe_nonneg (dist_nonneg (x := p) (y := q)),dist_nonneg (x := p) (y := q)]
end Height
end RitzPk.FitV9.Tube
end
