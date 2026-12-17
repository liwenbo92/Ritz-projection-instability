import RitzPk.LoadV5Compare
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

variable {s : Finset (Nodes m)} {x : E (m+2)} {w : Nodes m → ℝ}

theorem moment (ht : ∑ i, w i = 1) (hv : ∑ i, w i • loc ε i = x) :
    (∑ i, w i * amount (loc ε i)) = amount x := by
  have h := congrArg (CornerV5.height m) hv
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  change ∑ i, w i * height (loc ε i) = height x at h
  simp only [amount,← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,← sum_mul,ht,
    show ∀ a b : ℝ, a * (16*b) = 16*(a*b) from fun _ _ => by ring,← mul_sum,h,one_mul]

theorem peak (he : 0 < ε) (hu : ε ≤ 11/32)
    {k : D} {a : ℝ} (hl : Last k) (hs : Legal (loc ε) priority s)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ i, w i = 1)
    (hz : ∀ i, i ∉ s → w i = 0) (hv : ∑ i, w i • loc ε i = x)
    (hy : ∀ j, 0 ≤ mix k x a j)
    (ha : ∃ j, a * top m j = x j) :
    w (core none) = a ∧ w (core (some none)) = 0 := by
  have hc := compare hs hw ht hz hv hy
  have hk : w (ray true k) ≤ amount x - a := by
    have h := hc (ray true k) le_rfl
    simpa only [ray,mix_outer,if_true] using h
  have hn (i : D) (hi : i ≠ k) : w (ray true i) = 0 := by
    have h := hc _ (hl i)
    exact le_antisymm (by simpa [ray,mix_outer,Ne.symm hi] using h) (hw _)
  have h₁ : w (core none) ≤ a := by
    obtain ⟨j,hj⟩ := ha
    have h : ∑ i, w i * loc ε i j = x j := by
      simpa [Pi.single_apply] using congrArg (fun y : V => y j) hv
    apply le_of_mul_le_mul_right _ (top_positive m j)
    rw [hj,← h]
    exact single_le_sum (f:=fun i => w i * loc ε i j)
      (fun i _ => mul_nonneg (hw i) (loc_nonneg he.le hu i j)) (mem_univ (core none))
  have h₂ : amount x ≤ w (ray true k) + w (core none) - 2*w (core (some none)) := by
    rw [← moment ht hv]
    have hh : ∀ i : Nodes m, w i * amount (loc ε i) ≤
        spike (ray true k) (w (ray true k)) i + spike (core none) (w (core none)) i -
          spike (core (some none)) (2*w (core (some none))) i := by
      intro i
      have hp := hw i
      rw [amount,loc_height]
      rcases i with ⟨b,i⟩|b|_|(_|i)
      · cases b
        · simp [scale,spike,core,ray]; norm_num; linarith
        by_cases h : i = k
        · subst i; simp [scale,spike,core,ray]; norm_num
        have ht' : w (.inl (true,i)) = 0 := hn i h
        simp [scale,spike,core,ray,ht',Ne.symm h]
      all_goals simp [spike,core,ray]; norm_num <;> linarith
    simpa only [sum_sub_distrib,sum_add_distrib,spike_sum] using
      sum_le_sum (s:=univ) (fun i _ => hh i)
  constructor <;> linarith [hw (core (some none))]

end RitzPk.CornerV5.Placing
