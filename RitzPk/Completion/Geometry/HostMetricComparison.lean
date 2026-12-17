import RitzPk.Completion.Geometry.HostLowNormalization
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set Metric
open scoped BigOperators Topology

variable {d : ℕ}

/-- The whole determinant, expressed through an actual finite basis,
is smooth; continuity alone would not justify a Lipschitz estimate. -/
theorem operatorDet_contDiff :
    ContDiff ℝ 1 (fun M : E d →L[ℝ] E d => M.det) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have he (i j : Fin d) : ContDiff ℝ 1
      (fun M : E d →L[ℝ] E d => (LinearMap.toMatrix b b M.toLinearMap) i j) := by
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  have hformula : (fun M : E d →L[ℝ] E d => M.det)=
      (fun M => ∑ σ : Equiv.Perm (Fin d), ((σ.sign : ℤ) : ℝ) *
        ∏ i : Fin d, (LinearMap.toMatrix b b M.toLinearMap) (σ i) i) := by
    funext M
    change (M.toLinearMap).det = _
    rw [← LinearMap.det_toMatrix b M.toLinearMap,Matrix.det_apply']
  rw [hformula]
  exact ContDiff.sum (fun σ _ => contDiff_const.mul
    (contDiff_prod (fun i _ => he (σ i) i)))

/-- A fixed complete operator ball supplies a positive actual
determinant Lipschitz constant before any map or derivative is chosen. -/
theorem exists_operatorDet_lipschitz (B : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ M N : E d →L[ℝ] E d,
      ‖M‖≤B → ‖N‖≤B → |M.det-N.det|≤C*‖M-N‖ := by
  obtain ⟨K,hK⟩ := operatorDet_contDiff.contDiffOn.exists_lipschitzOnWith
    (by norm_num : (1 : WithTop ℕ∞)≠0)
    (convex_closedBall (0 : E d →L[ℝ] E d) B)
    (isCompact_closedBall (0 : E d →L[ℝ] E d) B)
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  intro M N hM hN
  have h := hK.dist_le_mul M
    (show M∈closedBall (0 : E d →L[ℝ] E d) B by simpa only [mem_closedBall,dist_zero_right] using hM)
    N
    (show N∈closedBall (0 : E d →L[ℝ] E d) B by simpa only [mem_closedBall,dist_zero_right] using hN)
  have he : |M.det-N.det|≤(K:ℝ)*‖M-N‖ := by
    simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs] using h
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

def coefficientFromFactors (M K : E d →L[ℝ] E d) : E d →L[ℝ] E d :=
  |M.det| • (K.comp K.adjoint)

theorem coefficientFromFactors_continuous :
    Continuous (fun q : (E d →L[ℝ] E d) × (E d →L[ℝ] E d) =>
      coefficientFromFactors q.1 q.2) :=
  (ContinuousLinearMap.continuous_det.comp continuous_fst).abs.smul
    (continuous_snd.clm_comp (ContinuousLinearMap.adjoint.continuous.comp continuous_snd))

theorem exists_operatorDet_bound (B : ℝ) (hB : 1≤B) :
    ∃ C : ℝ, 0<C ∧ ∀ M : E d →L[ℝ] E d, ‖M‖≤B → |M.det|≤C := by
  obtain ⟨D,hD,hdet⟩ := exists_operatorDet_lipschitz (d:=d) B
  refine ⟨D*(B+1)+1,by positivity,?_⟩
  intro M hM
  have hid : (ContinuousLinearMap.id ℝ (E d)).det=1 := by
    change (LinearMap.id : E d →ₗ[ℝ] E d).det=1
    exact LinearMap.det_id
  have hd := hdet M (ContinuousLinearMap.id ℝ (E d)) hM
    (ContinuousLinearMap.norm_id_le.trans hB)
  rw [hid] at hd
  have hnorm : ‖M-ContinuousLinearMap.id ℝ (E d)‖≤B+1 :=
    (norm_sub_le _ _).trans (add_le_add hM ContinuousLinearMap.norm_id_le)
  calc
    |M.det|≤|M.det-1|+1 := by
      have h := abs_add_le (M.det-1) (1:ℝ)
      simpa only [sub_add_cancel,abs_one] using h
    _≤D*(B+1)+1 := add_le_add
      (hd.trans (mul_le_mul_of_nonneg_left hnorm hD.le)) le_rfl

theorem coefficientFromFactors_pairing (M K : E d →L[ℝ] E d) (u v : E d) :
    inner ℝ u (coefficientFromFactors M K v)=
      |M.det| *inner ℝ (K.adjoint u) (K.adjoint v) := by
  rw [coefficientFromFactors,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,real_inner_smul_right]
  congr 1
  exact (K.adjoint_inner_left (K.adjoint v) u).symm

theorem gramFactor_norm (K : E d →L[ℝ] E d) :
    ‖K.comp K.adjoint‖≤‖K‖^2 := by
  have ha : ‖K.adjoint‖=‖K‖ := ContinuousLinearMap.adjoint.norm_map K
  simpa only [ha,pow_two] using ContinuousLinearMap.opNorm_comp_le K K.adjoint

theorem gramFactor_sub_id (K : E d →L[ℝ] E d) :
    K.comp K.adjoint-ContinuousLinearMap.id ℝ (E d)=
      (K-ContinuousLinearMap.id ℝ (E d)).comp K.adjoint +
        (K-ContinuousLinearMap.id ℝ (E d)).adjoint := by
  ext v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,map_sub,ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]
  abel

theorem gramFactor_sub_id_norm (K : E d →L[ℝ] E d) :
    ‖K.comp K.adjoint-ContinuousLinearMap.id ℝ (E d)‖≤
      (‖K‖+1)*‖K-ContinuousLinearMap.id ℝ (E d)‖ := by
  rw [gramFactor_sub_id]
  calc
    _≤‖(K-ContinuousLinearMap.id ℝ (E d)).comp K.adjoint‖+
        ‖(K-ContinuousLinearMap.id ℝ (E d)).adjoint‖ := norm_add_le _ _
    _≤‖K-ContinuousLinearMap.id ℝ (E d)‖*‖K.adjoint‖+
        ‖(K-ContinuousLinearMap.id ℝ (E d)).adjoint‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl
    _=(‖K‖+1)*‖K-ContinuousLinearMap.id ℝ (E d)‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map,ContinuousLinearMap.adjoint.norm_map]
      ring

theorem coefficientFromFactors_error (M K : E d →L[ℝ] E d)
    {B C : ℝ} (hB : 0≤B) (hC : 0≤C) (hK : ‖K‖≤B)
    (hdet : |M.det-1|≤C*‖M-ContinuousLinearMap.id ℝ (E d)‖) :
    ‖coefficientFromFactors M K-ContinuousLinearMap.id ℝ (E d)‖≤
      C*B^2*‖M-ContinuousLinearMap.id ℝ (E d)‖+
        (B+1)*‖K-ContinuousLinearMap.id ℝ (E d)‖ := by
  have hg : ‖K.comp K.adjoint‖≤B^2 :=
    (gramFactor_norm K).trans ((sq_le_sq₀ (norm_nonneg K) hB).mpr hK)
  have habs : |(|M.det|-1)|≤C*‖M-ContinuousLinearMap.id ℝ (E d)‖ :=
    (show |(|M.det| - 1)| ≤ |M.det - 1| by
      simpa only [Real.norm_eq_abs,abs_one] using abs_norm_sub_norm_le M.det (1:ℝ)).trans hdet
  have he : coefficientFromFactors M K-ContinuousLinearMap.id ℝ (E d)=
      (|M.det|-1) • (K.comp K.adjoint)+
        (K.comp K.adjoint-ContinuousLinearMap.id ℝ (E d)) := by
    rw [coefficientFromFactors,sub_smul,one_smul]
    abel
  rw [he]
  calc
    _≤‖(|M.det|-1) • (K.comp K.adjoint)‖+
        ‖K.comp K.adjoint-ContinuousLinearMap.id ℝ (E d)‖ := norm_add_le _ _
    _=|(|M.det|-1)| *‖K.comp K.adjoint‖+
        ‖K.comp K.adjoint-ContinuousLinearMap.id ℝ (E d)‖ := by
      rw [norm_smul,Real.norm_eq_abs]
    _≤(C*‖M-ContinuousLinearMap.id ℝ (E d)‖)*B^2+
        (B+1)*‖K-ContinuousLinearMap.id ℝ (E d)‖ := by
      apply add_le_add
      · exact mul_le_mul habs hg (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
      · exact (gramFactor_sub_id_norm K).trans
          (mul_le_mul_of_nonneg_right (add_le_add hK le_rfl) (norm_nonneg _))
    _=C*B^2*‖M-ContinuousLinearMap.id ℝ (E d)‖+
        (B+1)*‖K-ContinuousLinearMap.id ℝ (E d)‖ := by ring

/-- The actual nonlinear coefficient is controlled by the inverse
derivative difference with one constant fixed before A and D. -/
theorem exists_actualMetric_comparison (L : ℝ) (hL : 1≤L) :
    ∃ C : ℝ, 0<C ∧ ∀ A D : E d ≃L[ℝ] E d,
      ‖A.toContinuousLinearMap‖≤L → ‖A.symm.toContinuousLinearMap‖≤L →
      ‖D.toContinuousLinearMap‖≤L → ‖D.symm.toContinuousLinearMap‖≤L →
      ‖coefficientFromFactors (normalizedPairForward A D) (normalizedPairInverse A D)-
          ContinuousLinearMap.id ℝ (E d)‖≤
        C*‖D.symm.toContinuousLinearMap-A.symm.toContinuousLinearMap‖ := by
  have hLp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hB : 1≤L^2 := by nlinarith
  obtain ⟨Cdet,hCd,hdet⟩ := exists_operatorDet_lipschitz (d:=d) (L^2)
  let C := (Cdet*(L^2)^2+(L^2+1))*L
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro A D hA hAi hD hDi
  obtain ⟨hM,hK⟩ := normalizedPair_norm_bounds A D hLp.le hA hAi hD hDi
  have hid : ‖ContinuousLinearMap.id ℝ (E d)‖≤L^2 :=
    ContinuousLinearMap.norm_id_le.trans hB
  have hd : |(normalizedPairForward A D).det-1|≤
      Cdet*‖normalizedPairForward A D-ContinuousLinearMap.id ℝ (E d)‖ := by
    have hi : (ContinuousLinearMap.id ℝ (E d)).det=1 := by
      change (LinearMap.id : E d →ₗ[ℝ] E d).det=1
      exact LinearMap.det_id
    simpa only [hi] using
      hdet (normalizedPairForward A D) (ContinuousLinearMap.id ℝ (E d)) hM hid
  have hc := coefficientFromFactors_error (normalizedPairForward A D)
    (normalizedPairInverse A D) (sq_nonneg L) hCd.le hK hd
  obtain ⟨hMf,hKf⟩ := normalizedPair_error_bounds A D hA hD
  calc
    _≤Cdet*(L^2)^2*‖normalizedPairForward A D-ContinuousLinearMap.id ℝ (E d)‖+
        (L^2+1)*‖normalizedPairInverse A D-ContinuousLinearMap.id ℝ (E d)‖ := hc
    _≤Cdet*(L^2)^2*(L*‖D.symm.toContinuousLinearMap-A.symm.toContinuousLinearMap‖)+
        (L^2+1)*(L*‖D.symm.toContinuousLinearMap-A.symm.toContinuousLinearMap‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hMf (by positivity))
        (mul_le_mul_of_nonneg_left hKf (by positivity))
    _=C*‖D.symm.toContinuousLinearMap-A.symm.toContinuousLinearMap‖ := by dsimp [C]; ring

/-- The full operator norm is bounded by the complete column sum.
This works also in dimension zero and drops no coordinate. -/
theorem operatorNorm_le_columnSum (M : E d →L[ℝ] E d) :
    ‖M‖≤∑ i : Fin d,‖M (standardCoordinateVector i)‖ := by
  apply M.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro v
  have hrep : v=∑ i : Fin d,(v i) • standardCoordinateVector i := by
    ext j
    simp [standardCoordinateVector,PiLp.single_apply]
  have hcoord (i : Fin d) : |v i|≤‖v‖ := by
    have h := abs_real_inner_le_norm v (EuclideanSpace.basisFun (Fin d) ℝ i)
    simpa only [(EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one,mul_one,
      EuclideanSpace.inner_basisFun_real] using h
  calc
    ‖M v‖=‖∑ i : Fin d,(v i) • M (standardCoordinateVector i)‖ := by
      conv_lhs => rw [hrep]
      simp only [map_sum,map_smul]
    _≤∑ i : Fin d,‖(v i) • M (standardCoordinateVector i)‖ := norm_sum_le _ _
    _≤∑ i : Fin d,‖v‖*‖M (standardCoordinateVector i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)
    _=(∑ i : Fin d,‖M (standardCoordinateVector i)‖)*‖v‖ := by
      rw [← Finset.mul_sum,mul_comm]

theorem operatorNorm_sq_le_full_columns (M : E d →L[ℝ] E d) :
    ‖M‖^2≤(d:ℝ)*∑ i : Fin d,‖M (standardCoordinateVector i)‖^2 := by
  have hsq := (sq_le_sq₀ (norm_nonneg M)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr (operatorNorm_le_columnSum M)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1:ℝ)) (fun i => ‖M (standardCoordinateVector i)‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hcs
  exact hsq.trans hcs

end RitzPk.Completion.Geometry.Host
