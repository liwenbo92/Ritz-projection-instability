import RitzPk.Completion.Core.InverseNeighborCofactor
import RitzMain.Geometry.Coorientation
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set InnerProductSpace
open RitzPk.Completion.InverseNeighbor
open scoped Topology

variable {d : ℕ}

def orientedCofactorCovector (q : E d →L[ℝ] ℝ) (A : E d →L[ℝ] E d) :
    E d →L[ℝ] ℝ := (-A.det) • q.comp (operatorCofactor A)

def orientedCofactorVector (q : E d →L[ℝ] ℝ) (A : E d →L[ℝ] E d) : E d :=
  (toDual ℝ (E d)).symm (orientedCofactorCovector q A)

def orientedCofactorNormal (q : E d →L[ℝ] ℝ) (A : E d →L[ℝ] E d) : E d :=
  NormedSpace.normalize (orientedCofactorVector q A)

/-- The Riesz vector represents the literal oriented covector. -/
theorem orientedCofactorVector_inner (q : E d →L[ℝ] ℝ)
    (A : E d →L[ℝ] E d) (v : E d) :
    inner ℝ (orientedCofactorVector q A) v = orientedCofactorCovector q A v := by
  exact toDual_symm_apply

/-- Both determinant signs give the same outward coorientation. -/
theorem orientedCofactorVector_inner_image (q : E d →L[ℝ] ℝ)
    (A : E d →L[ℝ] E d) (v : E d) :
    inner ℝ (orientedCofactorVector q A) (A v) = -(A.det^2)*q v := by
  have he : operatorCofactor A (A v) = A.det • v := by
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply] using
      congrArg (fun B : E d →L[ℝ] E d => B v) (cofactor_comp_operator A)
  rw [orientedCofactorVector_inner]
  simp only [orientedCofactorCovector,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,he,map_smul,smul_eq_mul]
  ring

/-- Nonsingularity of the actual operator, not a nonzero-normal premise,
forces the constructed covector and vector to be nonzero. -/
theorem orientedCofactorVector_ne_zero {q : E d →L[ℝ] ℝ}
    (hq : q≠0) {A : E d →L[ℝ] E d} (hA : A.det≠0) :
    orientedCofactorVector q A ≠ 0 := by
  have hv : ∃ v : E d, q v≠0 := by
    by_contra h
    apply hq
    ext v
    by_contra hv
    exact h ⟨v,hv⟩
  obtain ⟨v,hv⟩ := hv
  intro hzero
  have hp := orientedCofactorVector_inner_image q A v
  rw [hzero,inner_zero_left] at hp
  have hnonzero : -(A.det^2)*q v≠0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hA)) hv
  exact hnonzero hp.symm

theorem orientedCofactorNormal_unit {q : E d →L[ℝ] ℝ}
    (hq : q≠0) {A : E d →L[ℝ] E d} (hA : A.det≠0) :
    ‖orientedCofactorNormal q A‖ = 1 :=
  NormedSpace.norm_normalize (orientedCofactorVector_ne_zero hq hA)

theorem orientedCofactorNormal_tangent (q : E d →L[ℝ] ℝ)
    (A : E d →L[ℝ] E d) {v : E d} (hv : q v=0) :
    inner ℝ (orientedCofactorNormal q A) (A v) = 0 := by
  rw [orientedCofactorNormal,NormedSpace.normalize,real_inner_smul_left,
    orientedCofactorVector_inner_image,hv,mul_zero,mul_zero]

theorem orientedCofactorNormal_outward {q : E d →L[ℝ] ℝ}
    (hq : q≠0) {A : E d →L[ℝ] E d} (hA : A.det≠0)
    {v : E d} (hv : 0<q v) :
    inner ℝ (orientedCofactorNormal q A) (A v) < 0 := by
  rw [orientedCofactorNormal,NormedSpace.normalize,real_inner_smul_left,
    orientedCofactorVector_inner_image]
  exact mul_neg_of_pos_of_neg
    (inv_pos.mpr (norm_pos_iff.mpr (orientedCofactorVector_ne_zero hq hA)))
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hA)) hv)

/-- The constructed normal has exactly the transported reference
tangent kernel; this equivalence includes every closed-face point. -/
theorem orientedCofactorNormal_inner_eq_zero_iff {q : E d →L[ℝ] ℝ}
    (hq : q≠0) {A : E d →L[ℝ] E d} (hA : A.det≠0) (v : E d) :
    inner ℝ (orientedCofactorNormal q A) (A v)=0 ↔ q v=0 := by
  rw [orientedCofactorNormal,NormedSpace.normalize,real_inner_smul_left,
    orientedCofactorVector_inner_image]
  have hnorm : ‖orientedCofactorVector q A‖≠0 :=
    norm_ne_zero_iff.mpr (orientedCofactorVector_ne_zero hq hA)
  simp only [mul_eq_zero,inv_ne_zero hnorm,neg_ne_zero.mpr (pow_ne_zero 2 hA),
    false_or]

/-- The actual inverse formula gives a continuous operator on the
nonsingular locus and avoids any continuity claim for chosen witnesses. -/
def determinantInverse (A : E d →L[ℝ] E d) : E d →L[ℝ] E d :=
  A.det⁻¹ • operatorCofactor A

theorem operator_comp_determinantInverse {A : E d →L[ℝ] E d} (hA : A.det≠0) :
    A.comp (determinantInverse A)=ContinuousLinearMap.id ℝ (E d) := by
  ext v
  have he := congrArg (fun B : E d →L[ℝ] E d => B v) (operator_comp_cofactor A)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply] at he
  simp only [determinantInverse,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,map_smul,he,smul_smul,
    inv_mul_cancel₀ hA,one_smul,ContinuousLinearMap.id_apply]

theorem determinantInverse_continuousOn :
    ContinuousOn (determinantInverse (d := d))
      {A : E d →L[ℝ] E d | A.det≠0} := by
  intro A hA
  exact ((ContinuousLinearMap.continuous_det.continuousAt.inv₀ hA).smul
    operatorCofactor_continuous.continuousAt).continuousWithinAt

theorem orientedCofactorVector_continuous (q : E d →L[ℝ] ℝ) :
    Continuous (orientedCofactorVector q) :=
  (toDual ℝ (E d)).symm.continuous.comp
    (ContinuousLinearMap.continuous_det.neg.smul
      (continuous_const.clm_comp operatorCofactor_continuous))

theorem orientedCofactorNormal_continuousAt {q : E d →L[ℝ] ℝ}
    (hq : q≠0) {A : E d →L[ℝ] E d} (hA : A.det≠0) :
    ContinuousAt (orientedCofactorNormal q) A := by
  have hv := (orientedCofactorVector_continuous q).continuousAt (x := A)
  exact (hv.norm.inv₀ (norm_ne_zero_iff.mpr
    (orientedCofactorVector_ne_zero hq hA))).smul hv

theorem orientedCofactorNormal_continuousOn {q : E d →L[ℝ] ℝ}
    (hq : q≠0) :
    ContinuousOn (orientedCofactorNormal q) {A : E d →L[ℝ] E d | A.det≠0} :=
  fun A hA => (orientedCofactorNormal_continuousAt hq hA).continuousWithinAt

/-- Nonsingularity witnesses already carried by the regular realization
supply exactly the determinant guard needed by the actual construction. -/
theorem det_ne_zero_of_continuousLinearEquiv (A : E d ≃L[ℝ] E d) :
    A.toContinuousLinearMap.det≠0 := by
  have he : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (E d) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe,A.symm_apply_apply]
  have hdet : A.symm.toContinuousLinearMap.det*A.toContinuousLinearMap.det=1 := by
    change A.symm.toContinuousLinearMap.toLinearMap.det*
      A.toContinuousLinearMap.toLinearMap.det=1
    rw [← LinearMap.det_comp]
    change (A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap).det=1
    rw [he]
    exact LinearMap.det_id
  intro hzero
  rw [hzero,mul_zero] at hdet
  norm_num at hdet

/-- An actual unit vector whose pullback is a negative multiple of the
inward covector is precisely the constructed outward normal. This is a
linear-algebra uniqueness statement, independent of any domain chart. -/
theorem orientedCofactorNormal_eq_of_unit_pairing
    (q : E d →L[ℝ] ℝ) (A : E d ≃L[ℝ] E d)
    {n : E d} (hn : ‖n‖=1) {c : ℝ} (hc : 0<c)
    (hpair : ∀ v : E d, inner ℝ n (A v)=-c*q v) :
    orientedCofactorNormal q A.toContinuousLinearMap=n := by
  have hdet := det_ne_zero_of_continuousLinearEquiv A
  have hscale : 0<A.toContinuousLinearMap.det^2/c :=
    div_pos (sq_pos_of_ne_zero hdet) hc
  have hz : orientedCofactorVector q A.toContinuousLinearMap =
      (A.toContinuousLinearMap.det^2/c) • n := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨v,rfl⟩ := A.surjective w
    erw [orientedCofactorVector_inner_image,real_inner_smul_left,hpair]
    field_simp [ne_of_gt hc]
    <;> ring
  rw [orientedCofactorNormal,hz,NormedSpace.normalize_smul_of_pos hscale,
    NormedSpace.normalize,hn,inv_one,one_smul]

end RitzPk.Completion.Geometry.PieceNormal
