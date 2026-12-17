import RitzPk.TubeV9Displacement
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
variable (B : GaugeLevel A) [NeZero d]

variable (X : Base Ω) (e : E d → E d)

def price (X : Base Ω) := max (outsideCost X) (insideCost X)

omit [NeZero d] in
theorem price_pos : 0 < price X :=
  lt_of_lt_of_le (inv_pos.mpr (div_pos (mul_pos X.A.c_pos X.B.time_pos) (by norm_num))) (le_max_left _ _)

theorem cheap {δ : ℝ} (hδ : 0 ≤ δ) (h : δ * price X ≤ 1/2)
    (he : ∀ x, ‖e x‖ ≤ δ) (hl : ∀ x y, dist (e x) (e y) ≤ δ * dist x y) :
    LipschitzWith (1/2 : ℝ≥0) (spread X e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  norm_num
  have h1 := (mul_le_mul_of_nonneg_left (le_max_left (outsideCost X) (insideCost X)) hδ).trans h
  have h2 := (mul_le_mul_of_nonneg_left (le_max_right (outsideCost X) (insideCost X)) hδ).trans h
  have out (z) (hz : z ∉ band X.B) : spread X e z = 0 := by
    rw [spread,extend,dif_neg hz]; rfl
  by_cases hx : x ∈ band X.B
  · obtain ⟨p,hp,s,hs,rfl⟩ := hx
    rw [formula_on X e hp hs]
    by_cases hy : y ∈ band X.B
    · obtain ⟨q,hq,t,ht,rfl⟩ := hy
      rw [formula_on X e hq ht]
      exact (within_band X e hδ he hl hp hq hs ht).trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)
    rw [out _ hy]
    exact (cross_zero X e hδ he hp hy s).trans (mul_le_mul_of_nonneg_right h1 dist_nonneg)
  rw [out _ hx,dist_comm,dist_comm x y]
  by_cases hy : y ∈ band X.B
  · obtain ⟨p,hp,s,hs,rfl⟩ := hy
    rw [formula_on X e hp hs]
    exact (cross_zero X e hδ he hp hx s).trans (mul_le_mul_of_nonneg_right h1 dist_nonneg)
  rw [out _ hy,dist_self]
  positivity

omit [NeZero d] in
theorem invariant_neg {Z : Height X K} {p : E d} (hp : X.B.g p = 0) (t : ℝ) :
    X.W.ζ (-(Z.v p t)) = X.W.ζ (-t) := by
  by_cases h : X.B.T/2/2 ≤ |t|
  · rw [Height.v,outside _ h]
  have hu := (Z.mono hp) (show -(X.B.T/2/2) < t by linarith [(abs_lt.mp (lt_of_not_ge h)).1])
  have hv : Z.v p (-(X.B.T/2/2)) = -(X.B.T/2/2) := by
    rw [Height.v,outside _ (by rw [abs_neg]; exact le_abs_self _)]
  have a (s : ℝ) (hs : -(X.B.T/2/2) < s) : X.W.ζ (-s) = 0 := by
    by_contra hn
    have ha := X.W.strip (subset_tsupport _ hn)
    rw [mem_ball,Real.dist_eq,abs_lt] at ha
    linarith [X.B.time_pos]
  rw [a _ (by linarith),a t (by linarith [(abs_lt.mp (lt_of_not_ge h)).1])]
end RitzPk.FitV9.Tube
end
