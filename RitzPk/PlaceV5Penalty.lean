import RitzPk.PlaceV5Form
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

def up (x : V) : ℝ := if x = top m then 1 else 0
def down (x : V) : ℝ := if x = bot m then 1 else 0
def datum (a b : ℝ) := a • up (m:=m) + b • down (m:=m)

theorem peaks (m : ℕ) : top m ≠ bot m := by
  intro h
  have hh := congrArg height h
  norm_num [bot,scale_height,top_height] at hh

theorem values (m : ℕ) (a b ε : ℝ) :
    datum a b (top m) = a ∧ datum a b (bot m) = b ∧
    ∀ i : Fin (m+1), datum a b (mid ε i) = 0 := by
  have hz (i : Fin (m+1)) : mid ε i ≠ top m ∧ mid ε i ≠ bot m := by
    constructor <;> intro h <;> have ht := congrArg height h <;>
      norm_num [bot,top_height,scale_height,mid_height] at ht
  simp [datum,up,down,peaks,(peaks m).symm,fun i => (hz i).1,fun i => (hz i).2]

def shellForm (m : ℕ) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32) :=
  physicalForm (mesh m he hu) up down

theorem shell_energy (m : ℕ) (he : 0 < ε) (hu : ε ≤ 11/32) (a b : ℝ) :
    (shellForm m he hu).Q a b = energy (mesh m he hu) (datum a b) :=
  physical_Q _ _ _ _ _

theorem shell_lower (m : ℕ) (he : 0 < ε) (hu : ε ≤ 11/32) (a b : ℝ) :
    penaltyConstant m / ε * (2*a+b)^2 ≤ (shellForm m he hu).Q a b := by
  rw [shell_energy]
  apply le_trans _ (energy_lower _ _ (needle m he hu))
  rw [needle_hull]
  let p := physicalCellNodalAffine (mesh m he hu).complex (datum a b) (needle m he hu)
  have h (j : Option (Option (Fin (m+1)))) :
      p.linear.toContinuousLinearMap (vertex ε j) + p 0 = datum a b (vertex ε j) := by
    change p.linear _ + p 0 = _
    rw [← show p (vertex ε j) = p.linear (vertex ε j) + p 0 from congrFun p.decomp _]
    exact physicalCellNodalAffine_at_vertex _ _ _ (mem_image_of_mem _ (mem_univ j))
  obtain ⟨ha,hb,hw⟩ := values m a b ε
  exact thin_penalty he _ (p 0) a b ((h none).trans ha)
    ((h (some none)).trans hb) (fun i => (h (some (some i))).trans (hw i))

end RitzPk.CornerV5.Placing
