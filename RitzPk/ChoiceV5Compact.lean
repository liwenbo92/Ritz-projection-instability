import RitzPk.ChoiceV5Count
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RitzPk.AffineInterior.Selection
open Finset Filter
open scoped Classical Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def extend {n : ℕ} (a : Prefix n) : Code := fun j => if hj : j < n then a ⟨j,hj⟩ else 0

theorem avoid (good : ℕ → Set Code) (hclosed : ∀ j, IsClosed (good j))
    (hb : ∀ j a b, a ∉ good j → b ∉ good j → (∀ i, i ≠ j → a i = b i) → a = b) :
    ∃ a, ∀ j, a ∈ good j := by
  suffices (⋂ j, good j).Nonempty by simpa [Set.Nonempty] using this
  apply CompactSpace.iInter_nonempty hclosed
  intro t
  let n := t.sup id + 1
  let s := fun j : Fin n => univ.filter (fun a : Prefix n => extend a ∉ good j.val)
  have hs (j : Fin n) (a : Prefix n) (ha : a ∈ s j) (b : Prefix n) (hb' : b ∈ s j)
      (he : ∀ i, i ≠ j → a i = b i) : a = b := by
    have h := hb _ _ _ (mem_filter.mp ha).2 (mem_filter.mp hb').2 (by
      intro i hi
      by_cases h : i < n
      · simpa only [extend,dif_pos h] using he ⟨i,h⟩ (fun e => hi (congrArg Fin.val e))
      simp only [extend,dif_neg h])
    funext i
    simpa [extend,i.isLt] using congrFun h i.val
  obtain ⟨a,ha⟩ := outside s hs
  refine ⟨extend a,Set.mem_iInter₂.mpr fun j hj => ?_⟩
  have hj' : j < n := Nat.lt_succ_of_le (le_sup (f:=id) hj)
  exact Classical.byContradiction fun h => ha ⟨j,hj'⟩ (mem_filter.mpr ⟨mem_univ _,h⟩)

end RitzPk.AffineInterior.Selection
