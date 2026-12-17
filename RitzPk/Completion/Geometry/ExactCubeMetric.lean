import RitzMain.Analysis.L2WeakGradient
import RitzMain.Geometry.MacroGridShape
import RitzMain.Realization.ScaleSelection

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.ExactCube
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open Set Metric
open scoped BigOperators

variable {d : ℕ}

/-- Positive scaling of a linear parametrization. Used also to divide
the linear part of a reference chart by its dyadic scale. -/
def scaledEquiv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (A : X ≃ₗ[ℝ] E d) (L : ℝ) (hL : 0 < L) : X ≃L[ℝ] E d :=
  (show X ≃ₗ[ℝ] E d from
    { toFun := fun x => L • A x
      invFun := fun y => L⁻¹ • A.symm y
      left_inv := by
        intro x
        simp only [map_smul,A.symm_apply_apply,smul_smul,inv_mul_cancel₀ hL.ne',one_smul]
      right_inv := by
        intro x
        simp only [map_smul,A.apply_symm_apply,smul_smul,mul_inv_cancel₀ hL.ne',one_smul]
      map_add' := by intro x y; simp only [map_add,smul_add]
      map_smul' := by
        intro s x
        change L • A (s • x) = s • (L • A x)
        rw [map_smul,smul_comm]
    }).toContinuousLinearEquiv

/-- Dilation in physical coordinates after the change of norm. -/
def dilation (d : ℕ) (L : ℝ) (hL : 0 < L) : (Fin d → ℝ) ≃L[ℝ] E d :=
  scaledEquiv (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm L hL

theorem affine_coordinate (w : E d) {L : ℝ} (hL : 0 < L)
    (x : Fin d → ℝ) (j : Fin d) :
    affineLinear (dilation d L hL) w x j = w j + L*x j := by
  rw [affineLinear_apply] <;> rfl

/-- Fixed distortion bounds solely for the P1 physical shape theorem. -/
theorem distortion (T : (Fin d → ℝ) ≃L[ℝ] E d) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (∀ z, a*‖z‖ ≤ ‖T z‖) ∧ (∀ z, ‖T z‖ ≤ b*‖z‖) := by
  let A := ‖T.symm.toContinuousLinearMap‖ + 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A⁻¹,‖T.toContinuousLinearMap‖+1,inv_pos.mpr hA,by positivity,?_,?_⟩
  · intro z
    have he : ‖z‖ ≤ A*‖T z‖ := by
      calc
        ‖z‖ = ‖T.symm (T z)‖ := by rw [T.symm_apply_apply]
        _ ≤ ‖T.symm.toContinuousLinearMap‖*‖T z‖ := T.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_lt_one.le) (norm_nonneg _)
    calc
      _ ≤ A⁻¹*(A*‖T z‖) := mul_le_mul_of_nonneg_left he (inv_pos.mpr hA).le
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hA.ne',one_mul]
  · intro z
    exact (T.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_lt_one.le) (norm_nonneg _))

/-- Closed physical box with lower corner c and edge h. -/
def cube (c : E d) (h : ℝ) : Set (E d) :=
  {x | ∀ j, c j ≤ x j ∧ x j ≤ c j + h}

theorem cube_closed (c : E d) (h : ℝ) : IsClosed (cube c h) := by
  have he : cube c h = ⋂ j : Fin d, {x : E d | c j ≤ x j ∧ x j ≤ c j + h} := by
    ext x
    simp only [cube,mem_iInter,mem_setOf_eq]
  rw [he]
  apply isClosed_iInter
  intro j
  have hj : Continuous (fun x : E d => x j) := PiLp.continuous_apply 2 _ j
  have hl : IsClosed {x : E d | c j ≤ x j} := isClosed_le continuous_const hj
  have hu : IsClosed {x : E d | x j ≤ c j+h} := isClosed_le hj continuous_const
  exact hl.inter hu

/-- A chart whose components are c_j+h t_j maps the unit cube exactly
onto this closed box, including every wall. -/
theorem cube_image (c : E d) {h : ℝ} (hh : 0 < h)
    (f : (Fin d → ℝ) → E d) (hf : ∀ t j, f t j = c j + h*t j) :
    f '' unitCube d = cube c h := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩ j
    rw [hf]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hh.le (ht j).1),
      add_le_add le_rfl (mul_le_of_le_one_right hh.le (ht j).2)⟩
  · intro x hx
    let t := fun j => (x j-c j)/h
    refine ⟨t,?_,?_⟩
    · intro j
      exact ⟨div_nonneg (sub_nonneg.mpr (hx j).1) hh.le,
        (div_le_one hh).mpr (by linarith [(hx j).2])⟩
    · ext j
      rw [hf]
      change c j + h*((x j-c j)/h) = x j
      rw [mul_div_cancel₀ _ hh.ne']
      ring

theorem cube_distance (c : E d) {h : ℝ} (hh : 0 ≤ h) (x : E d) (hx : x ∈ cube c h)
    (y : E d) (hy : y ∈ cube c h) : dist x y ≤ Real.sqrt (d:ℝ)*h := by
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hh)).mp
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _j : Fin d, h^2 := by
      apply Finset.sum_le_sum
      intro j _
      change (x j - y j)^2 ≤ h^2
      have hxy : |x j-y j| ≤ h := abs_le.mpr
        ⟨by linarith [(hx j).1,(hy j).2],by linarith [(hx j).2,(hy j).1]⟩
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hh).mpr hxy
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem diagonal_lower {h : ℝ} {x y : E d}
    (hdiff : ∀ j, x j - y j = h) : Real.sqrt (d:ℝ)*h ≤ dist x y := by
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [PiLp.sub_apply,hdiff,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,le_refl]

/-- One enclosing physical cube before every grid refinement. -/
theorem enclosing_cube (S : Set (E d)) (hS : Bornology.IsBounded S) :
    ∃ (N : ℕ) (w : E d), 0 < N ∧ S ⊆ interior (cube w (N:ℝ)) := by
  obtain ⟨R,hR,hbound⟩ := hS.exists_pos_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(R+1))
  have hN0 : (0:ℝ) < N := lt_trans (by positivity) hN
  let w : E d := WithLp.toLp 2 (fun _ : Fin d => -(R+1))
  have hball : ball (0 : E d) (R+1) ⊆ cube w (N:ℝ) := by
    intro x hx j
    have hnorm : ‖x‖ < R+1 := by simpa only [mem_ball,dist_zero_right] using hx
    have hc : |x j| < R+1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x j).trans_lt hnorm
    change -(R+1) ≤ x j ∧ x j ≤ -(R+1)+(N:ℝ)
    exact ⟨(abs_lt.mp hc).1.le,by linarith [(abs_lt.mp hc).2]⟩
  refine ⟨N,w,by exact_mod_cast hN0,?_⟩
  intro x hx
  apply interior_maximal hball isOpen_ball
  rw [mem_ball,dist_zero_right]
  exact (hbound x hx).trans_lt (lt_add_of_pos_right R zero_lt_one)

theorem resolution_scale {N : ℕ} (hN : 0 < N) (m : ℕ) :
    (N:ℝ)*((↑(N*2^m) : ℝ)⁻¹) = dyadic m := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,dyadic,one_div,inv_pow]
  field_simp [hn]

end RitzPk.Completion.Geometry.ExactCube
