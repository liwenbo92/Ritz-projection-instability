import RitzPk.TubeV9Core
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

def formula (p : E d) (s : ℝ) := X.W.ζ (-s) • e (cut X.B p)

def spread := extend X.B (formula X e) 0

theorem formula_on {p : E d} (hp : X.B.g p = 0) {s : ℝ} (hs : |s| ≤ X.B.T) :
    spread X e (X.A.ray p s) = formula X e p s := evaluate X.B _ _ hp hs

omit [NeZero d] in
theorem zero_away (s : ℝ) (hs : 3*X.B.T/4 ≤ |s|) : X.W.ζ (-s) = 0 := by
  by_contra h
  have a := X.W.strip (subset_tsupport _ h)
  rw [mem_ball,Real.dist_eq,abs_lt] at a
  have b := X.B.time_pos
  rcases le_or_gt s 0 with h'|h'
  · rw [abs_of_nonpos h'] at hs; linarith
  · rw [abs_of_pos h'] at hs; linarith

variable {δ : ℝ} (hδ : 0 ≤ δ) (he : ∀ x, ‖e x‖ ≤ δ)
  (hl : ∀ x y, dist (e x) (e y) ≤ δ * dist x y)
include he
theorem size (p : E d) (s : ℝ) : ‖formula X e p s‖ ≤ δ := by
  rw [formula,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (X.W.range' _)).trans (he _)

def outsideCost (X : Base Ω) := (X.A.c*X.B.T/32)⁻¹
def insideCost (X : Base Ω) := (2+(X.W.M:ℝ))*tubeCost X.A

include hδ in
theorem cross_zero {p x : E d} (hp : X.B.g p = 0) (hx : x ∉ band X.B) (s : ℝ) :
    dist (formula X e p s) 0 ≤ δ * outsideCost X * dist (X.A.ray p s) x := by
  have h := div_pos (mul_pos X.A.c_pos X.B.time_pos) (by norm_num : (0:ℝ) < 32)
  rw [dist_zero_right,outsideCost,mul_assoc,← div_eq_inv_mul]
  by_cases hs : |s| ≤ 3*X.B.T/4
  · exact (size X e he p s).trans
      (le_mul_of_one_le_right hδ ((one_le_div h).mpr (gap X.B hp hs hx)))
  rw [formula,zero_away X s (le_of_not_ge hs),zero_smul,norm_zero]
  positivity

include hδ hl in
theorem within_band {p q : E d} (hp : X.B.g p = 0) (hq : X.B.g q = 0)
    {s t : ℝ} (hs : |s| ≤ X.B.T) (ht : |t| ≤ X.B.T) :
    dist (formula X e p s) (formula X e q t) ≤
      δ * insideCost X * dist (X.A.ray p s) (X.A.ray q t) := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp (X.B.tube_lower hp hq hs ht)
  have hc := (cut_lip X.B).dist_le_mul p q
  norm_num at hc
  have hu := X.W.lip'.dist_le_mul (-s) (-t)
  rw [dist_neg_neg,Real.dist_eq,Real.dist_eq] at hu
  unfold formula
  apply (dist_triangle _ (X.W.ζ (-s) • e (cut X.B q)) _).trans
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,← dist_eq_norm,
    dist_eq_norm (X.W.ζ (-s) • e (cut X.B q)),← sub_smul,norm_smul,Real.norm_eq_abs]
  have ha := (mul_le_of_le_one_left dist_nonneg (X.W.range' (-s))).trans
    ((hl _ _).trans (mul_le_mul_of_nonneg_left hc hδ))
  have hb := mul_le_mul hu (he (cut X.B q)) (norm_nonneg _) (by positivity)
  apply (add_le_add ha hb).trans
  unfold insideCost
  linarith only [mul_le_mul_of_nonneg_left h1 hδ,
    mul_nonneg hδ (dist_nonneg (x := p) (y := q)),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hδ X.W.M.coe_nonneg)]
end RitzPk.FitV9.Tube
end
