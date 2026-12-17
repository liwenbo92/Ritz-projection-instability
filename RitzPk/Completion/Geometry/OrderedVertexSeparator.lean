import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Separating a missing ordered rank and layer

Each family occupies at most two consecutive integer layers. The times
are nonincreasing across strictly increasing base ranks. A rank can
carry both heights. Distinct simplices may use different pairs of layers.
No finiteness or injectivity of either label map is needed.
-/
set_option autoImplicit false
noncomputable section

namespace RitzPk.Completion.Geometry.Staircase

def OrderedLabels {ι : Type*} (r t : ι → ℕ) : Prop :=
  ∀ i j, t i ≤ t j + 1 ∧ (r i < r j → t j ≤ t i)

/-- A single function of the base rank, plus a linear time term,
vanishes weakly between the two families and is strict at the given
missing vertex. The base function will be interpolated on each facet. -/
theorem separator {ι κ : Type*} {r t : ι → ℕ} {s u : κ → ℕ}
    (h : OrderedLabels r t) (g : OrderedLabels s u) (i : ι)
    (hmiss : ¬ ∃ j, r i = s j ∧ t i = u j) :
    ∃ (f : ℕ → ℝ) (a : ℝ),
      (∀ k, 0 ≤ f (r k) + a * (t k : ℝ)) ∧
      0 < f (r i) + a * (t i : ℝ) ∧
      ∀ j, f (s j) + a * (u j : ℝ) ≤ 0 := by
  by_cases hr : ∃ j, r i = s j
  · obtain ⟨q,hq⟩ := hr
    have hne (j : κ) (hj : s j = r i) : u j ≠ t i :=
      fun he => hmiss ⟨j,hj.symm,he.symm⟩
    rcases lt_or_gt_of_ne (hne q hq.symm) with hlow | hhigh
    · let f : ℕ → ℝ := fun n => if n < r i then -(t i : ℝ) else 1 - (t i : ℝ)
      refine ⟨f,1,?_,?_,?_⟩
      · intro k
        by_cases hk : r k < r i
        · have ht : (t i : ℝ) ≤ t k := by exact_mod_cast (h k i).2 hk
          rw [show f (r k) = -(t i : ℝ) from if_pos hk]
          linarith only [ht]
        · have ht : (t i : ℝ) ≤ (t k : ℝ) + 1 := by exact_mod_cast (h i k).1
          rw [show f (r k) = 1 - (t i : ℝ) from if_neg hk]
          linarith only [ht]
      · rw [show f (r i) = 1 - (t i : ℝ) from if_neg (lt_irrefl _)]
        linarith
      · intro j
        have hu := (g j q).1
        by_cases hj : s j < r i
        · have hjt : (u j : ℝ) ≤ t i := by
            exact_mod_cast (show u j ≤ t i by omega)
          rw [show f (s j) = -(t i : ℝ) from if_pos hj]
          linarith only [hjt]
        · have hlt : u j < t i := by
            rcases (le_of_not_gt hj).eq_or_lt with he | he
            · have := hne j he.symm
              omega
            · exact ((g q j).2 (hq ▸ he)).trans_lt hlow
          have hjt : (u j : ℝ) + 1 ≤ t i := by
            exact_mod_cast (show u j + 1 ≤ t i by omega)
          rw [show f (s j) = 1 - (t i : ℝ) from if_neg hj]
          linarith only [hjt]
    · let f : ℕ → ℝ := fun n => if n ≤ r i then (t i : ℝ) + 1 else (t i : ℝ)
      refine ⟨f,-1,?_,?_,?_⟩
      · intro k
        by_cases hk : r k ≤ r i
        · have ht : (t k : ℝ) ≤ (t i : ℝ) + 1 := by exact_mod_cast (h k i).1
          rw [show f (r k) = (t i : ℝ) + 1 from if_pos hk]
          linarith only [ht]
        · have ht : (t k : ℝ) ≤ t i := by exact_mod_cast (h i k).2 (lt_of_not_ge hk)
          rw [show f (r k) = (t i : ℝ) from if_neg hk]
          linarith only [ht]
      · rw [show f (r i) = (t i : ℝ) + 1 from if_pos le_rfl]
        linarith
      · intro j
        have hu := (g q j).1
        by_cases hj : s j ≤ r i
        · have hgt : t i < u j := by
            rcases hj.eq_or_lt with he | he
            · have := hne j he
              omega
            · exact hhigh.trans_le ((g j q).2 (hq ▸ he))
          have hjt : (t i : ℝ) + 1 ≤ u j := by
            exact_mod_cast (show t i + 1 ≤ u j by omega)
          rw [show f (s j) = (t i : ℝ) + 1 from if_pos hj]
          linarith only [hjt]
        · have hjt : (t i : ℝ) ≤ u j := by
            exact_mod_cast (show t i ≤ u j by omega)
          rw [show f (s j) = (t i : ℝ) from if_neg hj]
          linarith only [hjt]
  · refine ⟨(fun n => if n = r i then 1 else 0),0,?_,?_,?_⟩
    · intro k
      by_cases hk : r k = r i <;> simp [hk]
    · simp
    · intro j
      have hj : s j ≠ r i := fun e => hr ⟨j,e.symm⟩
      simp [hj]

end RitzPk.Completion.Geometry.Staircase
