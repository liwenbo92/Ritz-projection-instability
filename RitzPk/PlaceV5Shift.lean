import RitzPk.PlaceV5Penalty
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
variable {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32)

def mover : Nodes m := core (some (some 0))
def tip (b : Bool) : ℝ := if b then 11/32 else -11/32

theorem pole_eq (m : ℕ) (ε : ℝ) (b : Bool) :
    loc (m:=m) ε (pole b) = mid (tip b) 0 := by
  ext j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) j <;>
    cases b <;> norm_num [pole,loc,mid,chart,tip,Ne.symm (Fin.succ_ne_zero _)]
  intro hk
  exact Fin.succ_ne_zero k (Fin.succ_injective _ hk)

theorem mid_shift (m : ℕ) (ε : ℝ) :
    mid (m:=m) ε 0 = mid 0 0 + ε • normal m := by
  unfold mid normal
  rw [← map_smul,← map_add]
  simp

theorem displacement (ε : ℝ) (w : Nodes m → ℝ) :
    ∑ i, w i • loc ε i = ∑ i, w i • loc 0 i + (w mover * ε) • normal m := by
  have h (i : Nodes m) : loc ε i = loc 0 i +
      (if mover = i then ε • normal m else 0) := by
    rcases i with ⟨b,i⟩|b|_|(_|i)
    all_goals try simp [mover,core,loc,vertex]
    by_cases hi : i = 0
    · subst i
      simpa using mid_shift m ε
    simp [mid,hi,Ne.symm hi]
  simp_rw [h,smul_add,smul_ite,smul_zero,sum_add_distrib]
  simp [mul_smul]

def spike (i : Nodes m) (a : ℝ) (j : Nodes m) : ℝ := if i = j then a else 0

theorem spike_sum (i : Nodes m) (a : ℝ) : ∑ j, spike i a j = a := by simp [spike]

theorem spike_loc (ε : ℝ) (i : Nodes m) (a : ℝ) :
    ∑ j, spike i a j • loc ε j = a • loc ε i := by simp [spike,ite_smul]

theorem balance (he : 0 < ε) (hu : ε < 11/32) (a : ℝ) :
    ∃ b : Bool, ∃ t : ℝ, 0 ≤ t ∧ (a = 0 → t = 0) ∧ a*ε+t*(tip b-ε) = 0 := by
  rcases le_total 0 a with h|h
  · refine ⟨false,a*ε/(11/32+ε),by positivity,fun h => by simp [h],?_⟩
    norm_num [tip]
    field_simp
    ring
  have hh := sub_pos.mpr hu
  refine ⟨true,(-a)*ε/(11/32-ε),div_nonneg (mul_nonneg (neg_nonneg.mpr h) he.le) hh.le,
    fun h => by simp [h],?_⟩
  simp only [tip,if_true,div_mul_cancel₀ _ hh.ne']
  ring

theorem recover (he : 0 < ε) (hu : ε < 11/32)
    {s : Finset (Nodes m)} {w : Nodes m → ℝ} (hw : circuit (loc 0) w)
    (hz : ∀ i, i ∉ s → w i = 0) :
    ∃ u, circuit (loc ε) u ∧ (∀ i, i ∉ s → 0 ≤ u i) ∧
      ∀ i : Bool × D, u (.inl i) = w (.inl i) := by
  obtain ⟨b,t,ht,ht0,hbal⟩ := balance he hu (w mover)
  refine ⟨w + spike (pole b) t - spike mover t,⟨?_,?_⟩,?_,?_⟩
  · simp only [Pi.sub_apply,Pi.add_apply,sum_sub_distrib,sum_add_distrib,spike_sum,hw.1]
    ring
  · simp only [Pi.sub_apply,Pi.add_apply,sub_smul,add_smul,sum_sub_distrib,sum_add_distrib,
      spike_loc,displacement ε w,hw.2,pole_eq]
    rw [show loc (m:=m) ε mover = mid ε 0 from rfl,mid_shift m ε,mid_shift m (tip b)]
    rw [show w mover * ε = -t*(tip b-ε) by linarith]
    module
  · intro i hi
    by_cases h : mover = i
    · subst i
      simp [hz _ hi,ht0 (hz _ hi),spike]
    simp [spike,h,hz _ hi]
    split <;> linarith
  intro i
  simp [spike,pole,mover,core]

end RitzPk.CornerV5.Placing
