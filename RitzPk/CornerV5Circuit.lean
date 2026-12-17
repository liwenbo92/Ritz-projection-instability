import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace RitzPk.CornerV5
variable {m : ℕ}
local notation "I" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+2))

/-- Coefficients of A, B and the equatorial vertices, in that order. -/
structure Weights (m : ℕ) where
  a : ℝ
  b : ℝ
  w : Fin (m+1) → ℝ

namespace Weights
def total (u : Weights m) := u.a + u.b + ∑ i, u.w i
def valid (u : Weights m) := u.total = 1 ∧ 0 ≤ u.a ∧ 0 ≤ u.b ∧ ∀ i, 0 ≤ u.w i
def positive (u : Weights m) := 0 < u.a ∧ 0 < u.b ∧ ∀ i, 0 < u.w i
def base (u : Weights m) := u.a = 0 ∨ u.b = 0
def axis (u : Weights m) := ∃ i, u.w i = 0
def proj (u : Weights m) (i : I) := (u.a + u.b/16)/((m:ℝ)+1) + (11/16)*u.w i
def slide (u : Weights m) (t : ℝ) : Weights m :=
  ⟨u.a - 2*((m:ℝ)+1)*t,u.b - ((m:ℝ)+1)*t,fun i => u.w i + 3*t⟩

theorem total_slide (u : Weights m) (t : ℝ) : (u.slide t).total = u.total := by
  simp [total,slide,sum_add_distrib]
  ring

theorem proj_slide (u : Weights m) (t : ℝ) : (u.slide t).proj = u.proj := by
  funext i
  unfold proj slide
  dsimp
  field_simp
  ring

theorem proj_sum (u : Weights m) :
    ∑ i, u.proj i = u.a + u.b/16 + 11/16*(∑ i, u.w i) := by
  simp only [proj,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem unique_relation {u v : Weights m} (h : u.total = v.total) (hp : u.proj = v.proj) :
    ∃! t, v = u.slide t := by
  have he := congrArg (fun f : I → ℝ => ∑ i, f i) hp
  rw [proj_sum,proj_sum] at he
  unfold total at h
  have ha : v.a = u.a - 2*(u.b-v.b) := by linarith
  let t := (u.b-v.b)/((m:ℝ)+1)
  have ht : ((m:ℝ)+1)*t = u.b-v.b := by unfold t;field_simp
  have hb : v.b = u.b - ((m:ℝ)+1)*t := by linarith
  have hw : v.w = fun i => u.w i + 3*t := by
    funext i
    have hi := congrFun hp i
    unfold proj at hi
    field_simp at hi
    apply mul_left_cancel₀ (show (m:ℝ)+1 ≠ 0 by positivity)
    linarith
  refine ⟨t,?_,?_⟩
  · have ha' : v.a = u.a - 2*((m:ℝ)+1)*t := by linarith
    exact (show v = Weights.mk v.a v.b v.w from rfl).trans
      (by rw [ha',hb,hw];rfl)
  · intro s hs
    have hs' := congrArg (fun p => p.w 0) hs
    simp only [slide] at hs'
    linarith [congrFun hw 0]

end Weights
end RitzPk.CornerV5
