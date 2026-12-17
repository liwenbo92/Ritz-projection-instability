import RitzPk.PlaceV5Layer
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

def height (x : V) := ∑ i, x i

theorem chart_height (z : ((Fin (m+1) → ℝ) × ℝ)) :
    height (chart m z) = ∑ i, z.1 i := by
  simp [height,chart,Fin.sum_univ_succ]
  ring

theorem top_height (m : ℕ) : height (top m) = 1 := by
  rw [top,chart_height]
  simp
  field_simp

theorem top_positive (m : ℕ) (i : Fin (m+2)) : 0 < top m i := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
    simp [top,chart] <;> positivity

theorem mid_height (ε : ℝ) (i : Fin (m+1)) : height (mid ε i) = 11/16 := by
  rw [mid,chart_height]
  simp

theorem single_height (a : ℝ) (i : D) :
    height (EuclideanSpace.single i a) = a := by
  simp [height]

theorem scale_height (c : ℝ) (x : V) : height (c • x) = c * height x := by
  simp [height,mul_sum]

theorem loc_height (ε : ℝ) (i : Nodes m) :
    height (loc ε i) =
      match i with
      | .inl (b,_) => scale b
      | .inr (.inr none) => 1
      | .inr (.inr (some none)) => 1/16
      | _ => 11/16 := by
  rcases i with ⟨b,i⟩|b|_|(_|i) <;>
    simp [loc,vertex,single_height,top_height,bot,scale_height,mid_height]

theorem loc_nonneg {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 11/32) (i : Nodes m) (j : D) :
    0 ≤ loc ε i j := by
  rcases i with ⟨b,i⟩|b|_|(_|i)
  · simp [loc,scale]; split_ifs <;> norm_num
  · simp [loc]; split_ifs <;> norm_num
  · exact (top_positive m j).le
  · simp only [loc,vertex,bot,PiLp.smul_apply,smul_eq_mul]
    exact mul_nonneg (by norm_num) (top_positive m j).le
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun k => ?_) l) j <;>
    simp [loc,vertex,mid,chart] <;> split_ifs <;> linarith

theorem walls (hm : 0 < m) (ε : ℝ) (i : Nodes m) :
    (∀ j, 0 < loc ε i j) ↔ i = core none ∨ i = core (some none) := by
  have hz (k : D) (a : ℝ) : ¬∀ j : D, 0 < (EuclideanSpace.single k a : V) j := by
    obtain ⟨j,hj⟩ := exists_ne k
    intro h
    simpa [hj] using h j
  rcases i with ⟨b,i⟩|b|_|(_|i)
  · exact iff_of_false (hz _ _) (by simp [core])
  · exact iff_of_false (hz _ _) (by simp [core])
  · exact iff_of_true (top_positive m) (Or.inl rfl)
  · exact iff_of_true (fun j => mul_pos (by norm_num : (0:ℝ)<1/16)
      (top_positive m j)) (Or.inr rfl)
  simp only [core,Sum.inr.injEq,Option.some.injEq,reduceCtorEq,or_self,iff_false]
  intro h
  by_cases hi : i = 0
  · have hh (k : Fin m) := h k.succ.succ
    simp [loc,vertex,mid,chart,hi] at hh
    simpa [Ne.symm (Fin.succ_ne_zero (⟨0,hm⟩ : Fin m))] using hh ⟨0,hm⟩
  simpa [loc,vertex,mid,chart,hi] using h 0

end RitzPk.CornerV5.Placing
