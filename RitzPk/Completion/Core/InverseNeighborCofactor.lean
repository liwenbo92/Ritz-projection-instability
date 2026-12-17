import RitzPk.Completion.Geometry.HostMetricComparison
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Instances.Matrix

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev Set Metric
open scoped Classical BigOperators

variable {d : ℕ}

def operatorMatrix : (E d →L[ℝ] E d) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun A := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A.toLinearMap
  map_add' A B := by
    change LinearMap.toMatrix _ _ (A.toLinearMap+B.toLinearMap)=_
    exact map_add (LinearMap.toMatrix _ _) A.toLinearMap B.toLinearMap
  map_smul' a A := by
    change LinearMap.toMatrix _ _ (a • A.toLinearMap)=_
    exact map_smul (LinearMap.toMatrix _ _) a A.toLinearMap

def matrixOperator : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (E d →L[ℝ] E d) where
  toFun A := (Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A).toContinuousLinearMap
  map_add' A B := by
    ext x : 1
    change (Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (A+B)) x = _
    rw [map_add]
    rfl
  map_smul' a A := by
    ext x : 1
    change (Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (a • A)) x = _
    rw [map_smul]
    rfl

@[simp] theorem operatorMatrix_matrixOperator (A : Matrix (Fin d) (Fin d) ℝ) :
    operatorMatrix (matrixOperator A) = A := by
  exact LinearMap.toMatrix_toLin _ _ A

@[simp] theorem matrixOperator_operatorMatrix (A : E d →L[ℝ] E d) :
    matrixOperator (operatorMatrix A) = A := by
  apply ContinuousLinearMap.coe_injective
  exact (Matrix.toLin_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A.toLinearMap)

theorem operatorMatrix_injective : Function.Injective (@operatorMatrix d) := by
  intro A B h
  have he := congrArg matrixOperator h
  simpa only [matrixOperator_operatorMatrix] using he

theorem operatorMatrix_comp (A B : E d →L[ℝ] E d) :
    operatorMatrix (A.comp B) = operatorMatrix A * operatorMatrix B := by
  exact LinearMap.toMatrix_comp _ _ _ A.toLinearMap B.toLinearMap

@[simp] theorem operatorMatrix_id :
    operatorMatrix (ContinuousLinearMap.id ℝ (E d)) = 1 := by
  exact LinearMap.toMatrix_id _

theorem operatorMatrix_det (A : E d →L[ℝ] E d) :
    (operatorMatrix A).det = A.det :=
  LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A.toLinearMap

/-- This is the genuine adjugate of the actual operator, with no
averaged or approximate derivative substituted. -/
def operatorCofactor (A : E d →L[ℝ] E d) : E d →L[ℝ] E d :=
  matrixOperator (operatorMatrix A).adjugate

theorem operatorCofactor_continuous : Continuous (@operatorCofactor d) :=
  matrixOperator.continuous_of_finiteDimensional.comp
    (operatorMatrix.continuous_of_finiteDimensional.matrix_adjugate)

theorem operatorCofactor_smul (a : ℝ) (A : E d →L[ℝ] E d) :
    operatorCofactor (a • A) = a^(d-1) • operatorCofactor A := by
  simp only [operatorCofactor, map_smul, Matrix.adjugate_smul, Fintype.card_fin]

theorem operator_comp_cofactor (A : E d →L[ℝ] E d) :
    A.comp (operatorCofactor A) = A.det • ContinuousLinearMap.id ℝ (E d) := by
  apply operatorMatrix_injective
  rw [operatorMatrix_comp, operatorCofactor, operatorMatrix_matrixOperator,
    Matrix.mul_adjugate, operatorMatrix_det, map_smul, operatorMatrix_id]

theorem cofactor_comp_operator (A : E d →L[ℝ] E d) :
    (operatorCofactor A).comp A = A.det • ContinuousLinearMap.id ℝ (E d) := by
  apply operatorMatrix_injective
  rw [operatorMatrix_comp, operatorCofactor, operatorMatrix_matrixOperator,
    Matrix.adjugate_mul, operatorMatrix_det, map_smul, operatorMatrix_id]

/-- Compactness is used only on the fixed unit operator ball.  The
constant depends on d, before any varying map, cell, or polynomial. -/
theorem exists_operatorCofactor_bound (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : E d →L[ℝ] E d,
      ‖operatorCofactor A‖ ≤ C*‖A‖^(d-1) := by
  have hcompact := isCompact_closedBall (0 : E d →L[ℝ] E d) 1
  obtain ⟨D,hD⟩ := hcompact.exists_bound_of_continuousOn
    operatorCofactor_continuous.continuousOn
  let C : ℝ := max 1 D
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro A
  by_cases hA : A = 0
  · subst A
    have hpow : (0 : ℝ)^(d-1) = 0 := zero_pow (by omega)
    have he : operatorCofactor (0 : E d →L[ℝ] E d) = 0 := by
      have hz := operatorCofactor_smul (d:=d) 0 (0 : E d →L[ℝ] E d)
      rw [hpow] at hz
      have hzero (M : E d →L[ℝ] E d) : (0 : ℝ) • M = 0 := by
        ext v : 1
        simp
      rw [hzero,hzero] at hz
      exact hz
    simp only [he,norm_zero,hpow,mul_zero,le_refl]
  · have hn : 0 < ‖A‖ := norm_pos_iff.mpr hA
    let B : E d →L[ℝ] E d := ‖A‖⁻¹ • A
    have hB : B ∈ closedBall (0 : E d →L[ℝ] E d) 1 := by
      rw [mem_closedBall,dist_zero_right]
      simp only [B,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne',le_refl]
    have hBC : ‖operatorCofactor B‖ ≤ C := (hD B hB).trans (le_max_right _ _)
    have hrecover : A = ‖A‖ • B := by
      simp only [B,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    calc
      _ = ‖‖A‖^(d-1) • operatorCofactor B‖ := by
        conv_lhs => rw [hrecover,operatorCofactor_smul]
      _ = ‖A‖^(d-1)*‖operatorCofactor B‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hn.le _)]
      _ ≤ ‖A‖^(d-1)*C := mul_le_mul_of_nonneg_left hBC (pow_nonneg hn.le _)
      _ = _ := mul_comm _ _

/-- The full reference covector is compared with its actual physical
chain-rule covector, paying only d-1 powers of the inverse derivative. -/
theorem covector_inverseJacobian_bound {C : ℝ} (hC : 0 ≤ C)
    (hcofactor : ∀ A : E d →L[ℝ] E d,
      ‖operatorCofactor A‖ ≤ C*‖A‖^(d-1))
    (q : E d →L[ℝ] ℝ) (B : E d →L[ℝ] E d) :
    |B.det| *‖q‖ ≤ C*‖B‖^(d-1)*‖q.comp B‖ := by
  have hid : (q.comp B).comp (operatorCofactor B) = B.det • q := by
    ext x
    have h := congrArg (fun A : E d →L[ℝ] E d => A x) (operator_comp_cofactor B)
    change q (B (operatorCofactor B x)) = B.det*q x
    rw [show B (operatorCofactor B x)=B.det • x by
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply] using h]
    exact q.map_smul B.det x
  calc
    _ = ‖B.det • q‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ = ‖(q.comp B).comp (operatorCofactor B)‖ := congrArg norm hid.symm
    _ ≤ ‖q.comp B‖*‖operatorCofactor B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖q.comp B‖*(C*‖B‖^(d-1)) :=
      mul_le_mul_of_nonneg_left (hcofactor B) (norm_nonneg _)
    _ = _ := by ring

/-- The familiar true-inverse formulation is a consequence of the
same polynomial adjugate.  This is not an extra hypothesis. -/
theorem inverse_norm_mul_det_bound {C : ℝ}
    (hcofactor : ∀ A : E d →L[ℝ] E d,
      ‖operatorCofactor A‖ ≤ C*‖A‖^(d-1))
    (A : E d ≃L[ℝ] E d) :
    ‖A.symm.toContinuousLinearMap‖*|A.toContinuousLinearMap.det| ≤
      C*‖A.toContinuousLinearMap‖^(d-1) := by
  have he : operatorCofactor A.toContinuousLinearMap =
      A.toContinuousLinearMap.det • A.symm.toContinuousLinearMap := by
    ext x : 1
    apply A.injective
    have h := congrArg (fun B : E d →L[ℝ] E d => B x)
      (operator_comp_cofactor A.toContinuousLinearMap)
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,map_smul,
      A.apply_symm_apply] using h
  have h := hcofactor A.toContinuousLinearMap
  rw [he,norm_smul,Real.norm_eq_abs] at h
  simpa only [mul_comm] using h

/-- The determinant's d-homogeneity gives its actual bound on an
arbitrary operator ball from one fixed unit-ball constant. -/
theorem exists_operatorDet_scaled_bound (d : ℕ) :
    ∃ J : ℝ,0<J ∧ ∀ K : ℝ,0<K → ∀ A : E d →L[ℝ] E d,
      ‖A‖≤K → |A.det|≤J*K^d := by
  obtain ⟨J,hJ,hunit⟩ := Geometry.Host.exists_operatorDet_bound (d:=d) 1 le_rfl
  refine ⟨J,hJ,?_⟩
  intro K hK A hA
  let B : E d →L[ℝ] E d := K⁻¹ • A
  have hB : ‖B‖≤1 := by
    unfold B
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hK),← div_eq_inv_mul]
    exact (div_le_one hK).mpr hA
  have hrecover : A=K • B := by simp only [B,smul_smul,mul_inv_cancel₀ hK.ne',one_smul]
  have hdet : A.det=K^d*B.det := by
    conv_lhs => rw [hrecover]
    change (K • B.toLinearMap).det=_
    rw [LinearMap.det_smul,finrank_euclideanSpace_fin]
  rw [hdet,abs_mul,abs_of_pos (pow_pos hK d)]
  exact (mul_le_mul_of_nonneg_left (hunit B hB) (pow_nonneg hK.le d)).trans_eq
    (mul_comm _ _)

end RitzPk.Completion.InverseNeighbor
