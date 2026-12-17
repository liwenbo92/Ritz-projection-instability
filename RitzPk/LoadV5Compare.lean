import RitzPk.LoadV5Waist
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

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ}

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

def patch (k : D) : Set V := {x | x ∈ zone m ∧ x k > amount x}

theorem mix_nonneg {k : D} {x : V} {a : ℝ} (hk : amount x ≤ x k)
    (ha : 0 ≤ a) (hu : a ≤ amount x) (hl : ∀ i, a * top m i ≤ x i) :
    ∀ j, 0 ≤ mix k x a j := by
  have hs (i j : Nodes m) (u : ℝ) (h : 0 ≤ u) : 0 ≤ spike i u j := by
    simp only [spike]; split <;> first | assumption | exact le_rfl
  intro j
  simp only [mix,Pi.add_apply,Finset.sum_apply]
  refine add_nonneg (add_nonneg (hs _ _ _ (sub_nonneg.mpr hu)) (hs _ _ _ ha))
    (sum_nonneg (fun i _ => hs _ _ _ (mul_nonneg (by norm_num) ?_)))
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases h : i = k
  · subst i
    have ht : top m k ≤ 1 := (single_le_sum (f:=fun j => top m j)
      (fun j _ => (top_positive m j).le) (mem_univ k)).trans_eq (top_height m)
    simp only [axis,PiLp.single_apply,if_true]
    nlinarith
  simp [axis,h,sub_nonneg,hl]

theorem mix_outer (k : D) (x : V) (a : ℝ) (i : Bool × D) :
    mix k x a (.inl i) = if (true,k) = i then amount x - a else 0 := by
  have h (j : D) : waist j ≠ .inl i := by
    intro e
    have hp := waist_late j i
    rw [e] at hp
    exact (lt_irrefl _ hp)
  simp [mix,Finset.sum_apply,spike,ray,core,h]

def Last (k : D) := ∀ i : D, priority (ray true i) ≤ priority (ray true k)

theorem last_exists (m : ℕ) : ∃ k : Fin (m+2), Last k := by
  obtain ⟨k,_,h⟩ := exists_max_image (univ : Finset (Fin (m+2)))
    (fun i => priority (ray true i)) univ_nonempty
  exact ⟨k,fun i => h i (mem_univ _)⟩

variable {s : Finset (Nodes m)} {x : E (m+2)} {w : Nodes m → ℝ}
theorem compare {k : D} {a : ℝ} (hs : Legal (loc ε) priority s)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ i, w i = 1)
    (hz : ∀ i, i ∉ s → w i = 0) (hv : ∑ i, w i • loc ε i = x)
    (hy : ∀ j, 0 ≤ mix k x a j) :
    ∀ i, priority i ≤ priority (ray true k) → w i ≤ mix k x a i := by
  obtain ⟨h1,h2⟩ := mix_eq k x a ε
  have hc : circuit (loc ε) (mix k x a - w) := by
    simp only [circuit,Pi.sub_apply,sub_smul,sum_sub_distrib,h1,h2,ht,hv,sub_self,and_self]
  intro i
  induction i using WellFounded.induction (measure (priority (m:=m))).wf with
  | h i ih =>
    intro hi
    apply sub_nonneg.mp
    apply hs _ hc (fun j hj => by simpa [hz j hj] using hy j)
    intro j hj
    have h := ih j hj (le_of_lt (lt_of_lt_of_le hj hi))
    have hn : mix k x a j = 0 := by
      rcases j with j|b|l
      · rw [mix_outer,if_neg]
        rintro rfl
        exact (not_lt_of_ge hi) hj
      all_goals have hp := ord_lt (true,k)
      all_goals simp only [priority,ray] at hi hj; omega
    exact sub_eq_zero.mpr (le_antisymm (hn.le.trans (hw j)) h)

end RitzPk.CornerV5.Placing
