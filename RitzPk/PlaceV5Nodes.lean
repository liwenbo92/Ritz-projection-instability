import RitzPk.PlaceV5Closed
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

def mark (m i : ℕ) := ((1/16:ℝ)^i) • top m

theorem mark_positive (m i : ℕ) (j : Fin (m+2)) : 0 < mark m i j :=
  mul_pos (by positivity : (0:ℝ) < (1/16:ℝ)^i) (top_positive _ _)

theorem mark_step (m i : ℕ) : mark m (i+1) = shrink m (mark m i) := by
  change ((1/16:ℝ)^(i+1)) • top m = (1/16:ℝ) • (1/16:ℝ)^i • top m
  rw [pow_succ',smul_smul]

theorem marks (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 11/32) (n : ℕ) (x : V) :
    x ∈ (stack m he hu n).complex.vertices ∧ (∀ i, 0 < x i) ↔
      ∃ i ≤ n, x = mark m i := by
  induction n generalizing x with
  | zero =>
    constructor
    · rintro ⟨hx,hp⟩
      obtain ⟨i,rfl⟩ := net_nodes (ap (m:=m) 1) capPri hx
      rcases i with _|(_|j)
      · simpa [ap] using hp 0
      · exact ⟨0,le_rfl,by simp [mark,ap]⟩
      obtain ⟨k,hk⟩ := exists_ne j
      simpa [ap,axis,hk] using hp k
    rintro ⟨i,hi,rfl⟩
    have h := (plug m).trace.center
    exact ⟨by rw [show i = 0 by omega]; simpa [stack,mark] using h,mark_positive m i⟩
  | succ n ih =>
    let B := stack m he hu n
    have hv : (innerBlock B).vertices = shrink m '' B.complex.vertices :=
      simplicialComplexAffineImage_vertices _ _ _
    have h : x ∈ (stack m he hu (n+1)).complex.vertices ↔
        x ∈ (innerBlock B).vertices ∨ x ∈ (layer m ε).vertices := Iff.rfl
    rw [h,hv]
    constructor
    · rintro ⟨(⟨y,hy,rfl⟩|hx),hp⟩
      · have ht : ∀ j, 0 < y j := by
          intro j
          have hj : 0 < (1/16:ℝ)*y j := hp j
          linarith
        obtain ⟨i,hi,rfl⟩ := (ih y).mp ⟨hy,ht⟩
        exact ⟨i+1,by omega,(mark_step _ _).symm⟩
      obtain ⟨i,rfl⟩ := net_nodes _ _ hx
      rcases (walls hm ε i).mp hp with rfl|rfl
      · exact ⟨0,by omega,by simp [loc,core,vertex,mark]⟩
      exact ⟨1,by omega,by simp [loc,core,vertex,mark,bot]⟩
    rintro ⟨i,hi,rfl⟩
    refine ⟨?_,mark_positive m i⟩
    cases i with
    | zero => exact Or.inr (by simpa [mark,scale] using (layer_trace m he true).center)
    | succ i =>
      exact Or.inl ⟨mark m i,((ih _).mpr ⟨i,by omega,rfl⟩).1,(mark_step m i).symm⟩

end RitzPk.CornerV5.Placing
