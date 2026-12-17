import RitzMain.Geometry.ChainSimplexBasis
import RitzMain.Geometry.FiniteDifferenceWeights
import Mathlib.Analysis.Convex.Combination

set_option autoImplicit false
open Set Finset
open scoped BigOperators

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

def orderedUnitSimplex {d : ℕ} (σ : Equiv.Perm (Fin d)) : Set (Fin d → ℝ) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ Antitone (x ∘ σ)}

theorem coordinateWeight_chainVertex_sum {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    ∑ k, coordinateWeight σ x k • chainVertex σ k = x := by
  ext j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chainVertex,
    mul_ite, mul_one, mul_zero, Equiv.apply_symm_apply] using
      coordinateWeight_tail σ x (σ.symm j)

theorem convex_orderedUnitSimplex {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Convex ℝ (orderedUnitSimplex σ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxbox, hxmono⟩ := hx
  obtain ⟨hybox, hymono⟩ := hy
  constructor
  · intro j
    change 0 ≤ a * x j + b * y j ∧ a * x j + b * y j ≤ 1
    constructor
    · exact add_nonneg (mul_nonneg ha (hxbox j).1) (mul_nonneg hb (hybox j).1)
    · calc
        _ ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hxbox j).2 ha)
          (mul_le_mul_of_nonneg_left (hybox j).2 hb)
        _ = 1 := by simpa using hab
  · intro i j hij
    change a * x (σ j) + b * y (σ j) ≤ a * x (σ i) + b * y (σ i)
    exact add_le_add (mul_le_mul_of_nonneg_left (hxmono hij) ha)
      (mul_le_mul_of_nonneg_left (hymono hij) hb)

theorem chainVertex_mem_orderedUnitSimplex {d : ℕ} (σ : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : chainVertex σ k ∈ orderedUnitSimplex σ := by
  constructor
  · intro j
    unfold chainVertex
    split_ifs <;> norm_num
  · intro i j hij
    change chainVertex σ k (σ j) ≤ chainVertex σ k (σ i)
    simp only [chainVertex, Equiv.symm_apply_apply]
    by_cases hj : j.val < k.val
    · have hi : i.val < k.val := lt_of_le_of_lt hij hj
      simp only [if_pos hj, if_pos hi, le_refl]
    · by_cases hi : i.val < k.val <;> simp [hj, hi]

theorem convexHull_chainVertex_subset_orderedUnitSimplex {d : ℕ}
    (σ : Equiv.Perm (Fin d)) :
    convexHull ℝ (range (chainVertex σ)) ⊆ orderedUnitSimplex σ := by
  apply convexHull_min _ (convex_orderedUnitSimplex σ)
  rintro _ ⟨k, rfl⟩
  exact chainVertex_mem_orderedUnitSimplex σ k

theorem orderedUnitSimplex_subset_convexHull_chainVertex {d : ℕ}
    (σ : Equiv.Perm (Fin d)) :
    orderedUnitSimplex σ ⊆ convexHull ℝ (range (chainVertex σ)) := by
  intro x hx
  have hmem := (convex_convexHull ℝ (range (chainVertex σ))).sum_mem
    (t := Finset.univ) (w := coordinateWeight σ x)
    (fun k _ => coordinateWeight_nonneg σ x hx.1 hx.2 k)
    (coordinateWeight_sum σ x)
    (fun k _ => subset_convexHull ℝ _ (mem_range_self k))
  simpa only [coordinateWeight_chainVertex_sum] using hmem

theorem convexHull_chainVertex_eq_orderedUnitSimplex {d : ℕ}
    (σ : Equiv.Perm (Fin d)) :
    convexHull ℝ (range (chainVertex σ)) = orderedUnitSimplex σ :=
  Subset.antisymm (convexHull_chainVertex_subset_orderedUnitSimplex σ)
    (orderedUnitSimplex_subset_convexHull_chainVertex σ)

theorem convexHull_chainBasis_eq_orderedUnitSimplex {d : ℕ}
    (σ : Equiv.Perm (Fin d)) :
    convexHull ℝ (range (chainBasis σ)) = orderedUnitSimplex σ := by
  simpa only [show (chainBasis σ : Fin (d + 1) → (Fin d → ℝ)) = chainVertex σ from rfl] using
    convexHull_chainVertex_eq_orderedUnitSimplex σ

end
end RitzMain.Geometry.OrderedRefinement
