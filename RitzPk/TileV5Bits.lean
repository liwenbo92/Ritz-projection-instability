import RitzPk.LoadV5Root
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

open scoped Distributions ContDiff RealInnerProductSpace

def cube (m : ℕ) (a : ℝ) : Set (E (m+2)) := {x | ∀ j, 0 ≤ x j ∧ x j ≤ a}

def bits (m : ℕ) := {x : E (m+2) | (∀ j, x j = 0 ∨ x j = 1) ∧ ∃ j, x j = 1}

theorem bits_finite (m : ℕ) : (bits m).Finite := by
  let e := WithLp.linearEquiv 2 ℝ (Fin (m+2) → ℝ)
  have h : (Set.univ.pi (fun _ : Fin (m+2) => ({0,1} : Set ℝ))).Finite :=
    Set.Finite.pi (fun _ => Set.toFinite _)
  apply (h.image e.symm).subset
  intro x hx
  exact ⟨e x,fun j _ => hx.1 j,e.symm_apply_apply x⟩

noncomputable instance (m : ℕ) : Fintype (bits m) := (bits_finite m).fintype

theorem axis_bit (i : D) : axis 1 i ∈ bits m := by
  refine ⟨fun j => ?_,i,by simp [axis]⟩
  by_cases h : j = i <;> simp [axis,h]

theorem bit_height {x : V} (hx : x ∈ bits m) : 1 ≤ height x := by
  obtain ⟨h,j,hj⟩ := hx
  exact hj.ge.trans (single_le_sum (f:=fun i => x i)
    (fun i _ => by rcases h i with e|e <;> simp [e]) (mem_univ j))

theorem low_bit {x : V} (hx : x ∈ bits m) (ht : height x = 1) :
    ∃ i, x = axis 1 i := by
  obtain ⟨h,j,hj⟩ := hx
  refine ⟨j,?_⟩
  ext i
  by_cases hi : i = j
  · simp [axis,hi,hj]
  have he : ∑ k ∈ (univ : Finset D).erase j, x k = 0 := by
    have hh := add_sum_erase univ (fun k => x k) (mem_univ j)
    change ∑ k, x k = 1 at ht
    linarith
  have hn := (sum_eq_zero_iff_of_nonneg (s:=univ.erase j) (f:=fun k => x k)
    (fun k _ => by rcases h k with e|e <;> simp [e])).mp he i (by simp [hi])
  simp [axis,hi,hn]

theorem cube_hull {x : V} (hx : x ∈ cube m 1) :
    x ∈ convexHull ℝ (insert 0 (bits m)) := by
  let e := WithLp.linearEquiv 2 ℝ (D → ℝ)
  let S := Set.univ.pi (fun _ : D => ({0,1} : Set ℝ))
  have h : e x ∈ convexHull ℝ S := by
    apply mem_convexHull_pi
    intro i _
    rw [convexHull_pair,segment_eq_Icc zero_le_one]
    exact hx i
  have hs : e.symm '' S ⊆ insert 0 (bits m) := by
    rintro _ ⟨y,hy,rfl⟩
    have hh (i : D) : y i = 0 ∨ y i = 1 := hy i (Set.mem_univ _)
    by_cases ht : ∃ j, y j = 1
    · exact Or.inr ⟨hh,ht⟩
    push Not at ht
    exact Or.inl (by ext i; exact (hh i).resolve_right (ht i))
  apply convexHull_mono hs
  change x ∈ convexHull ℝ (e.symm.toLinearMap '' S)
  rw [← e.symm.toLinearMap.image_convexHull]
  exact ⟨e x,h,e.symm_apply_apply x⟩

end RitzPk.CornerV5.Placing
