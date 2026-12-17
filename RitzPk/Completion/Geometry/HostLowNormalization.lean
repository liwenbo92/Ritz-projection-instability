import RitzPk.Completion.Geometry.HostLowCenter
import RitzPk.Completion.Geometry.HostContractedChart

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry.SmoothCut Set MeasureTheory Filter Metric
open scoped BigOperators ENNReal Topology

variable {d : ℕ}

def normalizedPairForward (A D : E d ≃L[ℝ] E d) : E d →L[ℝ] E d :=
  D.toContinuousLinearMap.comp A.symm.toContinuousLinearMap

def normalizedPairInverse (A D : E d ≃L[ℝ] E d) : E d →L[ℝ] E d :=
  A.toContinuousLinearMap.comp D.symm.toContinuousLinearMap

theorem normalizedPair_inverse (A D : E d ≃L[ℝ] E d) :
    (normalizedPairForward A D).comp (normalizedPairInverse A D)=
        ContinuousLinearMap.id ℝ (E d) ∧
    (normalizedPairInverse A D).comp (normalizedPairForward A D)=
        ContinuousLinearMap.id ℝ (E d) := by
  constructor <;> ext v <;>
    simp only [normalizedPairForward,normalizedPairInverse,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,
      A.symm_apply_apply,A.apply_symm_apply,D.symm_apply_apply,D.apply_symm_apply]

/-- Exact derivative difference, with the actual inverse on both sides. -/
theorem derivative_difference_factorization (A D : E d ≃L[ℝ] E d) :
    D.toContinuousLinearMap-A.toContinuousLinearMap=
      D.toContinuousLinearMap.comp
        ((A.symm.toContinuousLinearMap-D.symm.toContinuousLinearMap).comp
          A.toContinuousLinearMap) := by
  ext v
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,map_sub,A.symm_apply_apply,D.apply_symm_apply]

theorem derivative_difference_norm (A D : E d ≃L[ℝ] E d) {L : ℝ}
    (hL : 0≤L) (hA : ‖A.toContinuousLinearMap‖≤L)
    (hD : ‖D.toContinuousLinearMap‖≤L) :
    ‖D.toContinuousLinearMap-A.toContinuousLinearMap‖≤
      L^2*‖D.symm.toContinuousLinearMap-A.symm.toContinuousLinearMap‖ := by
  rw [derivative_difference_factorization]
  calc
    _≤‖D.toContinuousLinearMap‖ *
        ‖(A.symm.toContinuousLinearMap-D.symm.toContinuousLinearMap).comp
          A.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _≤L*(‖A.symm.toContinuousLinearMap-D.symm.toContinuousLinearMap‖*L) := by
      apply mul_le_mul hD
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
      · exact norm_nonneg _
      · exact hL
    _=L^2*‖D.symm.toContinuousLinearMap-A.symm.toContinuousLinearMap‖ := by
      rw [norm_sub_rev A.symm.toContinuousLinearMap D.symm.toContinuousLinearMap]
      ring

theorem normalizedPair_forward_sub_id (A D : E d ≃L[ℝ] E d) :
    normalizedPairForward A D-ContinuousLinearMap.id ℝ (E d)=
      D.toContinuousLinearMap.comp
        (A.symm.toContinuousLinearMap-D.symm.toContinuousLinearMap) := by
  ext v
  simp only [normalizedPairForward,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe,map_sub,D.apply_symm_apply]

theorem normalizedPair_inverse_sub_id (A D : E d ≃L[ℝ] E d) :
    normalizedPairInverse A D-ContinuousLinearMap.id ℝ (E d)=
      A.toContinuousLinearMap.comp
        (D.symm.toContinuousLinearMap-A.symm.toContinuousLinearMap) := by
  ext v
  simp only [normalizedPairInverse,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe,map_sub,A.apply_symm_apply]

/-- Both normalized errors have the sharper direct factor L. -/
theorem normalizedPair_error_bounds (A D : E d ≃L[ℝ] E d) {L : ℝ}
    (hA : ‖A.toContinuousLinearMap‖≤L) (hD : ‖D.toContinuousLinearMap‖≤L) :
    ‖normalizedPairForward A D-ContinuousLinearMap.id ℝ (E d)‖≤
        L*‖D.symm.toContinuousLinearMap-A.symm.toContinuousLinearMap‖ ∧
    ‖normalizedPairInverse A D-ContinuousLinearMap.id ℝ (E d)‖≤
        L*‖D.symm.toContinuousLinearMap-A.symm.toContinuousLinearMap‖ := by
  constructor
  · rw [normalizedPair_forward_sub_id]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [norm_sub_rev A.symm.toContinuousLinearMap D.symm.toContinuousLinearMap]
      exact mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  · rw [normalizedPair_inverse_sub_id]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

theorem normalizedPair_norm_bounds (A D : E d ≃L[ℝ] E d) {L : ℝ}
    (hL : 0≤L) (hA : ‖A.toContinuousLinearMap‖≤L)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L)
    (hD : ‖D.toContinuousLinearMap‖≤L)
    (hDi : ‖D.symm.toContinuousLinearMap‖≤L) :
    ‖normalizedPairForward A D‖≤L^2 ∧ ‖normalizedPairInverse A D‖≤L^2 := by
  constructor
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [pow_two] using mul_le_mul hD hAi (norm_nonneg _) hL)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [pow_two] using mul_le_mul hA hDi (norm_nonneg _) hL)

/-- The actual affine map is p + sigma A^{-1} xi on the whole space. -/
def lowAffineInsertion (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) : E d ≃ᵃ[ℝ] E d :=
  A.symm.toLinearEquiv.toAffineEquiv.trans (cutPhysicalSimilarity p σ hσ)

@[simp] theorem lowAffineInsertion_apply (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) (ξ : E d) :
    lowAffineInsertion p A σ hσ ξ=p+σ • A.symm ξ := by
  simp only [lowAffineInsertion,AffineEquiv.trans_apply,cutPhysicalSimilarity_apply]
  rfl

theorem lowAffineInsertion_hasFDerivAt (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) (ξ : E d) :
    HasFDerivAt (lowAffineInsertion p A σ hσ)
      (σ • A.symm.toContinuousLinearMap) ξ := by
  change HasFDerivAt (fun z => lowAffineInsertion p A σ hσ z) _ ξ
  simpa only [lowAffineInsertion_apply] using!
    (A.symm.toContinuousLinearMap.hasFDerivAt.const_smul σ).const_add p

/-- The same actual affine patch is contained in the reference
interior, and its nonlinear image lies in the exact physical radius r. -/
theorem lowAffineInsertion_image_bounds (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (p : E d) (A : E d ≃L[ℝ] E d)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L)
    {Q : Set (E d)} {RQ R r σ : ℝ} (hRQ : 0<RQ) (hR : 0<R)
    (hσ : 0<σ) (hrR : r≤R)
    (hQ : Q⊆ball (0:E d) RQ)
    (hclear : closedBall p (R/L)⊆interior T.refCell)
    (hsmall : σ*L^2*RQ≤r) :
    lowAffineInsertion p A σ hσ '' Q⊆interior T.refCell ∧
      (T.forward ∘ lowAffineInsertion p A σ hσ) '' Q⊆ball (T.forward p) r := by
  have hp : p∈interior T.refCell := hclear (mem_closedBall_self (div_pos hR hL.1).le)
  have hdist (ξ : E d) (hξ : ξ∈Q) :
      dist (lowAffineInsertion p A σ hσ ξ) p<σ*L*RQ := by
    have hn : ‖ξ‖<RQ := by simpa only [mem_ball,dist_zero_right] using hQ hξ
    calc
      _=σ*‖A.symm ξ‖ := by
        rw [lowAffineInsertion_apply,dist_eq_norm,add_sub_cancel_left,
          norm_smul,Real.norm_eq_abs,abs_of_pos hσ]
      _≤σ*(L*‖ξ‖) := mul_le_mul_of_nonneg_left
        ((A.symm.toContinuousLinearMap.le_opNorm ξ).trans
          (mul_le_mul_of_nonneg_right hAi (norm_nonneg _))) hσ.le
      _<σ*(L*RQ) := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left hn hL.1) hσ
      _=σ*L*RQ := by ring
  have hmargin : σ*L*RQ≤R/L := by
    apply (le_div_iff₀ hL.1).mpr
    nlinarith [hsmall.trans hrR]
  have hpatch : lowAffineInsertion p A σ hσ '' Q⊆interior T.refCell := by
    rintro _ ⟨ξ,hξ,rfl⟩
    exact hclear ((hdist ξ hξ).le.trans hmargin)
  refine ⟨hpatch,?_⟩
  rintro _ ⟨ξ,hξ,rfl⟩
  change dist (T.forward (lowAffineInsertion p A σ hσ ξ)) (T.forward p)<r
  calc
    _≤L*dist (lowAffineInsertion p A σ hσ ξ) p :=
      (hL.2 _ (interior_subset (hpatch ⟨ξ,hξ,rfl⟩)) p (interior_subset hp)).2
    _<L*(σ*L*RQ) := mul_lt_mul_of_pos_left (hdist ξ hξ) hL.1
    _≤r := by nlinarith [hsmall]

theorem lowAffineInsertion_scale_bounds {L RQ C r : ℝ}
    (hL : 0<L) (hRQ : 0<RQ) (hC : 0<C) (hr : 0<r)
    (hlarge : L^2*RQ≤C) :
    0<r/C ∧ (r/C)*L^2*RQ≤r := by
  refine ⟨div_pos hr hC,?_⟩
  have h := mul_le_mul_of_nonneg_left hlarge (div_pos hr hC).le
  have he : (r/C)*C=r := div_mul_cancel₀ r hC.ne'
  rw [he] at h
  nlinarith

def lowForwardFactor (T : MappedCell d) (A : E d ≃L[ℝ] E d) (y : E d) :
    E d →L[ℝ] E d :=
  (fderiv ℝ T.forward y).comp A.symm.toContinuousLinearMap

def lowInverseFactor (T : MappedCell d) (A : E d ≃L[ℝ] E d) (y : E d) :
    E d →L[ℝ] E d :=
  A.toContinuousLinearMap.comp (fderiv ℝ T.inverse (T.forward y))

theorem lowPhysicalMap_hasFDerivAt (T : MappedCell d) (p : E d)
    (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ) (ξ : E d)
    (hF : DifferentiableAt ℝ T.forward (lowAffineInsertion p A σ hσ ξ)) :
    HasFDerivAt (T.forward ∘ lowAffineInsertion p A σ hσ)
      (σ • lowForwardFactor T A (lowAffineInsertion p A σ hσ ξ)) ξ := by
  have hc := hF.hasFDerivAt.comp ξ (lowAffineInsertion_hasFDerivAt p A σ hσ ξ)
  convert! hc using 1
  ext v
  simp only [lowForwardFactor,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,map_smul]

/-- The actual two-sided derivative pair exists a.e. on every actual
reference subset of the original interior. No chart is extended. -/
theorem lowFactors_actual_pair_ae (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (hG : MapsTo T.inverse (interior T.cell) (interior T.refCell))
    {S : Set (E d)} (hS : MeasurableSet S) (hsub : S⊆interior T.refCell) :
    ∀ᵐ y ∂volume.restrict S, ∃ D : E d ≃L[ℝ] E d,
      HasFDerivAt T.forward D.toContinuousLinearMap y ∧
      HasFDerivAt T.inverse D.symm.toContinuousLinearMap (T.forward y) ∧
      ‖D.toContinuousLinearMap‖≤L ∧ ‖D.symm.toContinuousLinearMap‖≤L := by
  have hg := (ae_restrict_iff' isOpen_interior.measurableSet).mp
    (closedCell_ae_inverse_derivative T hL hG)
  have hf := (closedCell_ae_forward T hL
    (hg.filter_mono (ae_mono Measure.restrict_le_self))).filter_mono
      (ae_mono (Measure.restrict_mono_set volume (hsub.trans interior_subset)))
  filter_upwards [hf,ae_restrict_mem hS] with y hy hys
  obtain ⟨D,hDF,hDG,hDn,hDin⟩ := hy (hF (hsub hys))
  rw [T.leftInverse (interior_subset (hsub hys))] at hDF
  exact ⟨D,hDF,hDG,hDn,hDin⟩

theorem lowFactors_eq_actual_pair (T : MappedCell d) (A D : E d ≃L[ℝ] E d)
    {y : E d} (hDF : HasFDerivAt T.forward D.toContinuousLinearMap y)
    (hDG : HasFDerivAt T.inverse D.symm.toContinuousLinearMap (T.forward y)) :
    lowForwardFactor T A y=normalizedPairForward A D ∧
      lowInverseFactor T A y=normalizedPairInverse A D := by
  simp only [lowForwardFactor,lowInverseFactor,hDF.fderiv,hDG.fderiv,
    normalizedPairForward,normalizedPairInverse,and_self]

end RitzPk.Completion.Geometry.Host
