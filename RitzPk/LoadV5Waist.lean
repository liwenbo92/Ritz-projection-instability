import RitzPk.PlaceV5Weak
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

def waist : D → Nodes m :=
  Fin.cons (pole true) (Fin.cons (pole false)
    (fun i : Fin m => core (some (some i.succ))))

theorem waist_loc (ε : ℝ) (i : D) : loc ε (waist i) = axis (11/16) i := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · rfl
  · rfl
  simp only [waist,Fin.cons_succ,core,loc,vertex]
  ext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) j <;>
    simp [mid,chart,axis,Fin.succ_inj,Ne.symm (Fin.succ_ne_zero _)]
  · intro h
    exact (Fin.succ_ne_zero k (Fin.succ_injective _ h.symm)).elim
  simp [eq_comm]

theorem waist_late (i : D) (j : Bool × D) : priority (.inl j) < priority (waist i) := by
  have h := ord_lt j
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun k => ?_) l) i <;>
    simp only [waist,Fin.cons_succ,Fin.cons_zero,core,pole,priority] <;> omega

def amount (x : V) : ℝ := (16*height x-11)/5

def mix (k : D) (x : V) (a : ℝ) : Nodes m → ℝ :=
  spike (ray true k) (amount x - a) + spike (core none) a +
    ∑ i, spike (waist i) ((16/11:ℝ) *
      (x - a • top m - (amount x-a) • axis 1 k) i)

theorem mix_eq (k : D) (x : V) (a ε : ℝ) :
    (∑ j, mix k x a j) = 1 ∧ (∑ j, mix k x a j • loc ε j) = x := by
  let z := x - a • top m - (amount x-a) • axis 1 k
  have hz : height z = height x - a - (amount x-a) := by
    have hs (v w : V) : height (v-w) = height v - height w := by simp [height,sum_sub_distrib]
    rw [hs,hs,scale_height,scale_height,top_height,axis,single_height]
    ring
  constructor
  · simp only [mix,Pi.add_apply,Finset.sum_apply,sum_add_distrib,spike_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i => spike (waist i) (16/11*z i) j)]
    simp only [spike_sum,← mul_sum]
    change amount x - a + a + (16/11:ℝ) * height z = _
    rw [hz]
    unfold amount
    ring
  simp only [mix,Pi.add_apply,Finset.sum_apply,add_smul,Finset.sum_smul,sum_add_distrib,spike_loc]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i => spike (waist i) (16/11*z i) j • loc ε j)]
  simp only [spike_loc,waist_loc,mul_smul,← smul_sum,radial_sum]
  change (amount x - a) • axis 1 k + a • top m + (16/11:ℝ) • (11/16:ℝ) • z = x
  unfold z
  module

end RitzPk.CornerV5.Placing
