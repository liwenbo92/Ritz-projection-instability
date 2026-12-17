import RitzPk.Completion.Geometry.IntrinsicJacobian
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Intrinsic
open RitzMain.Analysis.Sobolev
open scoped BigOperators Classical

variable {d : ℕ}

def eraseRow (b : Module.Basis (Fin d) ℝ (E d)) (i : Fin d) : E d →L[ℝ] E d :=
  ContinuousLinearMap.id ℝ (E d) - (b.coord i).toContinuousLinearMap.smulRight (b i)

private theorem moved_off_row (i : Fin d) (σ : Equiv.Perm (Fin d)) (h : σ ≠ 1) :
    ∃ j, σ j ≠ i ∧ σ j ≠ j := by
  obtain ⟨j,hj⟩ : ∃ j, σ j ≠ j := by
    by_contra! hf
    exact h (Equiv.ext hf)
  by_cases he : σ j = i
  · have hi : σ i ≠ i := fun hh => hj (he.trans (σ.injective (hh.trans he.symm)))
    exact ⟨i,hi,hi⟩
  exact ⟨j,he,hj⟩

theorem replaceRow_det (b : Module.Basis (Fin d) ℝ (E d)) (i : Fin d)
    (l : E d →L[ℝ] ℝ) :
    (eraseRow b i + l.smulRight (b i)).det = l (b i) := by
  let A := eraseRow b i + l.smulRight (b i)
  let M := LinearMap.toMatrix b b A.toLinearMap
  have entry (r j : Fin d) : M r j =
      (if j = r then 1 else 0) -
        (if j = i then 1 else 0) * (if i = r then 1 else 0) +
        l (b j) * (if i = r then 1 else 0) := by
    rw [show M r j = b.repr (A (b j)) r by exact LinearMap.toMatrix_apply b b A.toLinearMap r j]
    change b.repr (b j - b.repr (b j) i • b i + l (b j) • b i) r = _
    simp only [map_add,map_sub,map_smul,Finsupp.add_apply,Finsupp.sub_apply,
      Finsupp.smul_apply,smul_eq_mul,Module.Basis.repr_self,Finsupp.single_apply]
  change A.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix b A.toLinearMap, Matrix.det_apply']
  change (∑ σ : Equiv.Perm (Fin d), ((σ.sign : ℤ) : ℝ) * ∏ j, M (σ j) j) = _
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · have hprod : (∏ j, M j j) = l (b i) := by
      rw [Finset.prod_eq_single i]
      · simp [entry]
      · intro j _ hj
        simp [entry,hj,Ne.symm hj]
      · simp
    simpa using hprod
  · intro σ _ hσ
    obtain ⟨j,hji,hjj⟩ := moved_off_row i σ hσ
    have hM : M (σ j) j = 0 := by simp [entry,Ne.symm hji,Ne.symm hjj]
    rw [Finset.prod_eq_zero (f := fun j => M (σ j) j) (Finset.mem_univ j) hM,mul_zero]
  · simp

theorem eraseRow_det (b : Module.Basis (Fin d) ℝ (E d)) (i : Fin d) :
    (eraseRow b i).det = 0 := by
  have he : eraseRow b i + (0 : E d →L[ℝ] ℝ).smulRight (b i) = eraseRow b i := by
    ext x
    simp
  rw [← he,replaceRow_det] <;> rfl

theorem det_comp_clm (A B : E d →L[ℝ] E d) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

end RitzPk.Completion.Geometry.Intrinsic
