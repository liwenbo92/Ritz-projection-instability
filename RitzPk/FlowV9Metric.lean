import RitzPk.FlowV9Faces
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

open Completion Completion.Geometry
variable (B : GaugeLevel A)

open Presentation Completion.HighDim.SourceRelative
variable [NeZero d] {q N : ℕ} {D : Data Ω q N}

variable {Y : (projected X D).Flattening}
namespace Weld
variable (J : Weld X D Y)

theorem bases (x y : E d) :
    dist (base Y x) (base Y y) ≤ 3*dist x y ∧ dist x y ≤ 3*dist (base Y x) (base Y y) := by
  have h : LipschitzWith 2 (cut X.B).symm := X.B.inverse_lip _ _
  have e := (h.comp Y.lip).dist_le_mul x y
  have f := (Y.inv.comp (cut_lip X.B)).dist_le_mul (base Y x) (base Y y)
  simp only [Function.comp_apply,base,Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply] at e f
  unfold base
  constructor <;> norm_num at * <;> linarith

theorem bi (H : Height X K) {x y : E d}
    (hx : x ∈ frontier (Y.D : Set (E d))) (hy : y ∈ frontier (Y.D : Set (E d)))
    {s t : ℝ} (hs : |s| ≤ X.B.T) (ht : |t| ≤ X.B.T) :
    dist (J.prismMap H (x,s)) (J.prismMap H (y,t)) ≤
      ((↑((1+1/2)*Height.bound X K : ℝ≥0) : ℝ) * tubeCost X.A * 3) * dist (x,s) (y,t) ∧
    dist (x,s) (y,t) ≤ ((↑(Height.bound X K*2 : ℝ≥0) : ℝ) * tubeCost X.A * 3) *
      dist (J.prismMap H (x,s)) (J.prismMap H (y,t)) := by
  let u := X.A.ray (base Y x) s
  let v := X.A.ray (base Y y) t
  have hu := (J.bounds H).1.dist_le_mul u v
  have hl := (J.bounds H).2.dist_le_mul (J.full H u) (J.full H v)
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at hl
  have e := bases (Y := Y) x y
  have c := tubeCost_pos X.A
  have low := X.B.tube_lower (base_label hx).2.1 (base_label hy).2.1 hs ht
  have up := X.B.tube_upper (base Y x) (base Y y) s ht
  have cmp {a b : ℝ} (he : a ≤ 3*b) : max a |s-t| ≤ 3 * max b |s-t| := by
    apply max_le <;> linarith [le_max_left b |s-t|,le_max_right b |s-t|,abs_nonneg (s-t)]
  rw [Prod.dist_eq,Real.dist_eq]
  constructor
  · rw [mul_assoc,mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left
      (up.trans (mul_le_mul_of_nonneg_left (cmp e.1) c.le)) (NNReal.coe_nonneg _))
  apply (cmp e.2).trans
  have b := low.trans (mul_le_mul_of_nonneg_left hl c.le)
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 3)).trans_eq
    (by change 3 * (tubeCost X.A * (_ * dist (J.full H u) (J.full H v))) =
          _ * dist (J.full H u) (J.full H v)
        ring)

end Weld
end RitzPk.FitV9.Tube
end
