import RitzPk.Polynomial.DerivativeDegree
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set
variable {d : ℕ}

/-- Degree zero is separated from degree reduction by natural subtraction. -/
theorem cut_constant_eval (c : Coefficients d 0) (x y : E d) :
    evalPolynomial c x = evalPolynomial c y := by
  have h0 (a : Exponent d 0) (i : Fin d) : exponent a i = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (a.val i).isLt)
  simp only [evalPolynomial, monomial, h0, pow_zero]

/-- The derivative along the chord is nonzero somewhere on the carrier.
Otherwise the mean-value inequality with bound zero identifies the two
endpoint values. No nonvanishing off the carrier would suffice here. -/
theorem cut_facet_chord_derivative {K : Set (E d)} (hK : Convex ℝ K)
    {k : ℕ} (c : Coefficients d (k+1)) (a b : E d)
    (ha : a ∈ K) (hb : b ∈ K) (hz : evalPolynomial c a = 0)
    (hne : evalPolynomial c b ≠ 0) :
    ∃ q : Coefficients d k, evalPolynomial q = directional (b-a) (evalPolynomial c) ∧
      ∃ x ∈ K, evalPolynomial q x ≠ 0 := by
  have hp : evalPolynomial c ∈ totalDegreeSpace d (k+1) := ⟨c,rfl⟩
  have hd : directional (b-a) (evalPolynomial c) ∈ totalDegreeSpace d k := by
    simpa only [Nat.add_sub_cancel] using directional_totalDegree_mem (b-a) hp
  obtain ⟨q,hq⟩ := (mem_totalDegreeSpace_iff _).mp hd
  refine ⟨q,hq,?_⟩
  by_contra hzero
  let γ : ℝ → E d := fun t => a + t • (b-a)
  have hγ (t : ℝ) : HasDerivAt γ (b-a) t := by
    simpa [γ] using ((hasDerivAt_id' t).smul_const (b-a)).const_add a
  have hder (t : ℝ) : HasDerivAt (evalPolynomial c ∘ γ)
      (directional (b-a) (evalPolynomial c) (γ t)) t :=
    ((totalDegree_contDiff hp).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      t (hγ t)
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖directional (b-a) (evalPolynomial c) (γ t)‖ ≤ (0 : ℝ) := by
    have hmem : γ t ∈ K := by
      have hid : γ t = (1-t) • a + t • b := by
        simp only [γ, smul_sub, sub_smul, one_smul]
        abel
      rw [hid]
      exact hK ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hvan : evalPolynomial q (γ t) = 0 := by
      by_contra hne'
      exact hzero ⟨γ t,hmem,hne'⟩
    simp only [← hq, hvan, norm_zero, le_refl]
  have hmean := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hder t).hasDerivWithinAt) hbound
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ1 : γ 1 = b := by
    simp only [γ, one_smul]
    abel
  have he : ‖evalPolynomial c b‖ ≤ 0 := by
    simpa only [Function.comp_apply, hγ1, hγ0, hz, sub_zero, zero_mul] using hmean
  exact hne (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))

end RitzPk.Completion.Geometry
