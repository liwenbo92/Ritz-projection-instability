import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-!
Genuine affine bases for the ordered chain simplices of a real coordinate cube.

Consecutive chain differences are permuted coordinate vectors. They therefore
span the entire vector space; the dimension criterion then proves affine
independence of the actual `d + 1` chain vertices. The construction includes
`d = 0` and assumes no mesh, covering, determinant, or independence witness.
-/

set_option autoImplicit false
open Affine Set

namespace RitzMain.Geometry.OrderedRefinement

/-- The `k`th chain vertex has ones in the first `k` coordinates ordered by `σ`. -/
def chainVertex {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) : Fin d → ℝ :=
  fun j => if (σ.symm j).val < k.val then 1 else 0

@[simp] theorem chainVertex_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    chainVertex σ 0 = 0 := by
  ext j
  simp [chainVertex]

@[simp] theorem chainVertex_last {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    chainVertex σ (Fin.last d) = 1 := by
  ext j
  simp [chainVertex, (σ.symm j).isLt]

/-- Every consecutive edge of the chain is an actual permuted coordinate vector. -/
theorem chainVertex_succ_sub_castSucc {d : ℕ} (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    chainVertex σ j.succ - chainVertex σ j.castSucc = Pi.single (σ j) 1 := by
  classical
  ext k
  by_cases hk : k = σ j
  · subst k
    simp [chainVertex]
  · have hval : (σ.symm k).val ≠ j.val := by
      intro hv
      have he : σ.symm k = j := Fin.ext hv
      have he' : k = σ j := by simpa using congrArg σ he
      exact hk he'
    have hiff : (σ.symm k).val < j.val + 1 ↔ (σ.symm k).val < j.val := by
      omega
    simp [chainVertex, hiff, hk, Ne.symm hk]

/-- The genuine differences between chain vertices span every coordinate direction. -/
theorem chainVertex_vectorSpan_eq_top {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    vectorSpan ℝ (Set.range (chainVertex σ)) = ⊤ := by
  classical
  apply (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℝ (Fin d))).2
  intro j
  have h := vsub_mem_vectorSpan ℝ
    (Set.mem_range_self (σ.symm j).succ :
      chainVertex σ (σ.symm j).succ ∈ Set.range (chainVertex σ))
    (Set.mem_range_self (σ.symm j).castSucc :
      chainVertex σ (σ.symm j).castSucc ∈ Set.range (chainVertex σ))
  simpa only [vsub_eq_sub, chainVertex_succ_sub_castSucc, Equiv.apply_symm_apply,
    Pi.basisFun_apply] using h

/-- The chain vertices affinely span the full coordinate space, including dimension zero. -/
theorem chainVertex_affineSpan_eq_top {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    affineSpan ℝ (Set.range (chainVertex σ)) = ⊤ := by
  exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
    ℝ (Fin d → ℝ) (Fin d → ℝ) (Set.range_nonempty (chainVertex σ))).2
      (chainVertex_vectorSpan_eq_top σ)

/-- The `d + 1` chain vertices are affinely independent in the `d` dimensional space. -/
theorem chainVertex_affineIndependent {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    AffineIndependent ℝ (chainVertex σ) := by
  apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ (chainVertex σ)
    (by simp : Fintype.card (Fin (d + 1)) = d + 1)).2
  rw [chainVertex_vectorSpan_eq_top σ]
  simp [Module.finrank_pi]

/-- The actual affine basis of the ordered chain simplex, in every dimension. -/
noncomputable def chainBasis {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ) where
  toFun := chainVertex σ
  ind' := chainVertex_affineIndependent σ
  tot' := chainVertex_affineSpan_eq_top σ

@[simp] theorem chainBasis_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    chainBasis σ k = chainVertex σ k := rfl

end RitzMain.Geometry.OrderedRefinement
