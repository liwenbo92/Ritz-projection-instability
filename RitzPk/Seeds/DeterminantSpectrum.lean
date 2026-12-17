import RitzPk.Response.RealEigenpair
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators

private theorem shifted_factor_lower (W : ℝ) (hW : 1 < W) (z : ℂ)
    (hz : ‖z‖ ≤ 1) : W-1 ≤ ‖(W:ℂ)-z‖ := by
  have htri : ‖(W:ℂ)‖ ≤ ‖(W:ℂ)-z‖+‖z‖ := by
    calc
      _ = ‖((W:ℂ)-z)+z‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < W)] at htri
  linarith

theorem shifted_multiset_product_lower (r : Multiset ℂ) (W : ℝ) (hW : 1 < W)
    (hr : ∀ z ∈ r, ‖z‖ ≤ 1) :
    (W-1)^r.card ≤ ‖(r.map (fun z => (W:ℂ)-z)).prod‖ := by
  revert hr
  induction r using Multiset.induction_on with
  | empty => intro hr; simp
  | @cons z r ih =>
    intro hr
    have hz : ‖z‖ ≤ 1 := hr z (by simp)
    have ht : ∀ u ∈ r, ‖u‖ ≤ 1 := fun u hu => hr u (by simp [hu])
    have hm := mul_le_mul (shifted_factor_lower W hW z hz) (ih ht)
      (pow_nonneg (sub_nonneg.mpr hW.le) _) (norm_nonneg _)
    simpa [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,norm_mul,
      pow_succ,mul_comm] using hm

/-- The roots of the actual monic polynomial are produced with their
full algebraic multiplicities. -/
theorem monic_exists_expanding_root (p : Polynomial ℂ) (hp : p.Monic)
    (W : ℝ) (hW : 1 < W)
    (hsmall : ‖p.eval (W:ℂ)‖ < (W-1)^p.natDegree) :
    ∃ z : ℂ, p.IsRoot z ∧ 1 < ‖z‖ := by
  by_contra hn
  push_neg at hn
  have hr : ∀ z ∈ p.roots, ‖z‖ ≤ 1 := by
    intro z hz
    exact hn z ((Polynomial.mem_roots hp.ne_zero).mp hz)
  have hl := shifted_multiset_product_lower p.roots W hW hr
  rw [IsAlgClosed.card_roots_eq_natDegree] at hl
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp] at hsmall
  exact (not_lt_of_ge hl) hsmall

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A characteristic root is turned into a genuine nonzero complex
eigenvector.  This does not require diagonalizability or normality. -/
theorem matrix_eigenvector_of_charpoly_root (M : Matrix ι ι ℂ) (z : ℂ)
    (hz : M.charpoly.IsRoot z) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ M.mulVec v = z • v := by
  classical
  let T : Matrix ι ι ℂ := Matrix.scalar ι z-M
  have hdet : T.det = 0 := by
    change (Matrix.scalar ι z-M).det = 0
    rw [← Matrix.eval_charpoly]
    exact hz
  have hni : ¬ Function.Injective T.mulVec := by
    intro hi
    have hu : IsUnit T := Matrix.mulVec_injective_iff_isUnit.mp hi
    have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hu
    rw [hdet] at hd
    exact not_isUnit_zero hd
  change ¬ ∀ u v, T.mulVec u = T.mulVec v → u = v at hni
  push_neg at hni
  obtain ⟨u,v,huv,hne⟩ := hni
  refine ⟨u-v,sub_ne_zero.mpr hne,?_⟩
  have hzv : T.mulVec (u-v) = 0 := by rw [Matrix.mulVec_sub,huv,sub_self]
  have hscalar (w : ι → ℂ) : (Matrix.scalar ι z).mulVec w = z • w := by
    ext i
    change (Matrix.diagonal (fun _ : ι => z)).mulVec w i = z*w i
    exact Matrix.mulVec_diagonal _ _ _
  change (Matrix.scalar ι z-M).mulVec (u-v) = 0 at hzv
  rw [Matrix.sub_mulVec,hscalar] at hzv
  exact (sub_eq_zero.mp hzv).symm

theorem matrix_expanding_eigenvector_of_det (M : Matrix ι ι ℂ) (W : ℝ)
    (hW : 1 < W)
    (hsmall : ‖(Matrix.scalar ι (W:ℂ)-M).det‖ < (W-1)^Fintype.card ι) :
    ∃ z : ℂ, ∃ v : ι → ℂ, v ≠ 0 ∧ M.mulVec v = z • v ∧ 1 < ‖z‖ := by
  have heval : ‖M.charpoly.eval (W:ℂ)‖ < (W-1)^M.charpoly.natDegree := by
    simpa only [Matrix.eval_charpoly,Matrix.charpoly_natDegree_eq_dim] using hsmall
  obtain ⟨z,hz,hgain⟩ := monic_exists_expanding_root M.charpoly M.charpoly_monic W hW heval
  obtain ⟨v,hv,hMv⟩ := matrix_eigenvector_of_charpoly_root M z hz
  exact ⟨z,v,hv,hMv,hgain⟩

private theorem permutation_sign_norm (σ : Equiv.Perm ι) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- An elementary determinant estimate with one controlled column and
a bound on all remaining entries.  The explicit n! loss is retained. -/
theorem det_norm_le_small_column (A : Matrix ι ι ℝ) (j₀ : ι) (ε L : ℝ)
    (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hsmall : ∀ i, ‖A i j₀‖ ≤ ε)
    (hrest : ∀ i j, j ≠ j₀ → ‖A i j‖ ≤ L) :
    ‖A.det‖ ≤ (Nat.factorial (Fintype.card ι) : ℝ)*ε*L^(Fintype.card ι-1) := by
  classical
  have hterm (σ : Equiv.Perm ι) :
      ‖((Equiv.Perm.sign σ : ℤ) : ℝ)*(∏ j, A (σ j) j)‖ ≤
        ε*L^(Fintype.card ι-1) := by
    rw [norm_mul,permutation_sign_norm,one_mul,norm_prod]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => ‖A (σ j) j‖) (Finset.mem_univ j₀)]
    have hp : (∏ j ∈ Finset.univ.erase j₀, ‖A (σ j) j‖) ≤
        L^(Fintype.card ι-1) := by
      calc
        _ ≤ ∏ _j ∈ Finset.univ.erase j₀, L := by
          apply Finset.prod_le_prod (fun j hj => norm_nonneg _)
          intro j hj
          exact hrest (σ j) j (Finset.mem_erase.mp hj).1
        _ = _ := by simp
    exact mul_le_mul (hsmall (σ j₀)) hp
      (Finset.prod_nonneg (fun j hj => norm_nonneg _)) hε
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm ι,
        ‖((Equiv.Perm.sign σ : ℤ) : ℝ)*(∏ j, A (σ j) j)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ε*L^(Fintype.card ι-1) :=
      Finset.sum_le_sum (fun σ hσ => hterm σ)
    _ = _ := by simp [Fintype.card_perm,mul_assoc]

theorem det_norm_le_small_row (A : Matrix ι ι ℝ) (i₀ : ι) (ε L : ℝ)
    (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hsmall : ∀ j, ‖A i₀ j‖ ≤ ε)
    (hrest : ∀ i j, i ≠ i₀ → ‖A i j‖ ≤ L) :
    ‖A.det‖ ≤ (Nat.factorial (Fintype.card ι) : ℝ)*ε*L^(Fintype.card ι-1) := by
  have h := det_norm_le_small_column A.transpose i₀ ε L hε hL hsmall
    (fun i j hj => hrest j i hj)
  simpa only [Matrix.det_transpose] using h

/-- Complexification of an actual real matrix, with no assumed root
enumeration. -/
theorem real_matrix_expanding_eigenvector_of_det (M : Matrix ι ι ℝ) (W : ℝ)
    (hW : 1 < W)
    (hsmall : ‖(Matrix.scalar ι W-M).det‖ < (W-1)^Fintype.card ι) :
    ∃ z : ℂ, ∃ v : ι → ℂ, v ≠ 0 ∧
      (M.map Complex.ofReal).mulVec v = z • v ∧ 1 < ‖z‖ := by
  apply matrix_expanding_eigenvector_of_det (M.map Complex.ofReal) W hW
  have he : Matrix.scalar ι (W:ℂ)-M.map Complex.ofReal =
      (Matrix.scalar ι W-M).map Complex.ofReal := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar,Matrix.diagonal,hij]
  rw [he]
  change ‖(Complex.ofRealHom.mapMatrix (Matrix.scalar ι W-M)).det‖ < _
  rw [← Complex.ofRealHom.map_det]
  simpa using hsmall

/-- The other rows are an essential hypothesis.  A small row alone is
insufficient for this conclusion for nonnormal matrices. -/
theorem real_matrix_expanding_of_small_row (M : Matrix ι ι ℝ) (i₀ : ι)
    (W ε L : ℝ) (hW : 1 < W) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hsmall : ∀ j, ‖(Matrix.scalar ι W-M) i₀ j‖ ≤ ε)
    (hrest : ∀ i j, i ≠ i₀ → ‖(Matrix.scalar ι W-M) i j‖ ≤ L)
    (hgap : (Nat.factorial (Fintype.card ι) : ℝ)*ε*L^(Fintype.card ι-1) <
      (W-1)^Fintype.card ι) :
    ∃ z : ℂ, ∃ v : ι → ℂ, v ≠ 0 ∧
      (M.map Complex.ofReal).mulVec v = z • v ∧ 1 < ‖z‖ := by
  exact real_matrix_expanding_eigenvector_of_det M W hW
    ((det_norm_le_small_row _ i₀ ε L hε hL hsmall hrest).trans_lt hgap)

end Matrix

section RealPair
variable {ι X : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup X] [Module ℝ X]

/-- Real and imaginary coordinates of a produced complex eigenvector
give exactly the real pair used by the response-tree detector. -/
theorem expandingPair_of_matrix_eigenvector (b : Module.Basis ι ℝ X)
    (M : Module.End ℝ X) (z : ℂ) (v : ι → ℂ) (hv : v ≠ 0)
    (hMv : ((LinearMap.toMatrix b b M).map Complex.ofReal).mulVec v = z • v)
    (hgain : 1 < ‖z‖) : Nonempty (ExpandingPair M) := by
  classical
  let x : X := b.equivFun.symm (fun i => (v i).re)
  let y : X := b.equivFun.symm (fun i => (v i).im)
  have hx : b.equivFun x = fun i => (v i).re := b.equivFun.apply_symm_apply _
  have hy : b.equivFun y = fun i => (v i).im := b.equivFun.apply_symm_apply _
  have hr : (LinearMap.toMatrix b b M).mulVec (fun i => (v i).re) =
      z.re • (fun i => (v i).re)-z.im • (fun i => (v i).im) := by
    ext i
    have h := congrArg Complex.re (congrFun hMv i)
    simpa [Matrix.mulVec,dotProduct,Complex.mul_re,smul_eq_mul] using h
  have hi : (LinearMap.toMatrix b b M).mulVec (fun i => (v i).im) =
      z.im • (fun i => (v i).re)+z.re • (fun i => (v i).im) := by
    ext i
    have h := congrArg Complex.im (congrFun hMv i)
    simpa [Matrix.mulVec,dotProduct,Complex.mul_im,smul_eq_mul,add_comm] using h
  have hcoord (u : X) : b.equivFun (M u) =
      (LinearMap.toMatrix b b M).mulVec (b.equivFun u) :=
    (LinearMap.toMatrix_mulVec_repr b b M u).symm
  refine ⟨⟨x, y, z.re, z.im, ?_, ?_, ?_, ?_⟩⟩
  · by_contra hz
    push_neg at hz
    apply hv
    funext i
    apply Complex.ext
    · have h := congrFun hx i
      simpa [hz.1] using h.symm
    · have h := congrFun hy i
      simpa [hz.2] using h.symm
  · apply b.equivFun.injective
    rw [hcoord,hx,hr,map_sub,map_smul,map_smul,hx,hy]
  · apply b.equivFun.injective
    rw [hcoord,hy,hi,map_add,map_smul,map_smul,hx,hy]
  · have h := Complex.one_lt_normSq_iff.mpr hgain
    simpa only [Complex.normSq_apply,pow_two] using h

end RealPair
end RitzPk
