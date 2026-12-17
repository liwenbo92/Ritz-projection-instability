import RitzPk.Completion.Geometry.HostMetricComparison
import RitzPk.Completion.Geometry.HostInteriorChangeVariables

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped BigOperators ENNReal Topology

variable {d : ℕ}

def inverseDeviationSquare (T : MappedCell d) (A : E d ≃L[ℝ] E d) (x : E d) : ℝ :=
  ∑ i : Fin d,‖(fderiv ℝ T.inverse x-A.symm.toContinuousLinearMap)
    (standardCoordinateVector i)‖^2

theorem inverseDeviationSquare_nonneg (T : MappedCell d) (A : E d ≃L[ℝ] E d)
    (x : E d) : 0≤ inverseDeviationSquare T A x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem inverseDeviationSquare_measurable (T : MappedCell d) (A : E d ≃L[ℝ] E d) :
    Measurable (inverseDeviationSquare T A) := by
  apply Finset.measurable_sum
  intro i hi
  have he : Continuous (fun M : E d →L[ℝ] E d => M (standardCoordinateVector i)) :=
    continuous_id.clm_apply continuous_const
  exact (he.norm.pow 2).measurable.comp ((measurable_fderiv ℝ T.inverse).sub measurable_const)

theorem inverseDeviationSquare_bound (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (A : E d ≃L[ℝ] E d)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L) {x : E d} (hx : x∈interior T.cell) :
    inverseDeviationSquare T A x≤4*(d:ℝ)*L^2 := by
  have hn : ‖fderiv ℝ T.inverse x-A.symm.toContinuousLinearMap‖≤2*L :=
    (norm_sub_le _ _).trans (by linarith [inverse_fderiv_norm_le T hL hx,hAi])
  have hc (i : Fin d) :
      ‖(fderiv ℝ T.inverse x-A.symm.toContinuousLinearMap) (standardCoordinateVector i)‖≤2*L := by
    have h := (fderiv ℝ T.inverse x-A.symm.toContinuousLinearMap).le_opNorm
      (standardCoordinateVector i)
    rw [standardCoordinateVector_eq_basis,(EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one,
      mul_one] at h
    rw [standardCoordinateVector_eq_basis]
    exact h.trans hn
  calc
    _≤∑ _i : Fin d,(2*L)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (by norm_num : (0:ℝ)≤2) hL.1.le)).mpr (hc i)
    _=4*(d:ℝ)*L^2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem inverseDeviationSquare_integrable (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (A : E d ≃L[ℝ] E d)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L)
    {S : Set (E d)} (hS : MeasurableSet S) (hfinite : volume S≠⊤)
    (hsub : S⊆interior T.cell) : IntegrableOn (inverseDeviationSquare T A) S volume := by
  have hi : IntegrableOn (fun _ : E d => 4*(d:ℝ)*L^2) S volume := integrableOn_const hfinite
  apply hi.mono' (inverseDeviationSquare_measurable T A).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (inverseDeviationSquare_nonneg T A x)]
  exact inverseDeviationSquare_bound T hL A hAi (hsub hx)

def lowReferenceMetric (T : MappedCell d) (A : E d ≃L[ℝ] E d) (y : E d) :
    E d →L[ℝ] E d :=
  coefficientFromFactors (lowForwardFactor T A y) (lowInverseFactor T A y)

def lowMetricField (T : MappedCell d) (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) (ξ : E d) : E d →L[ℝ] E d :=
  lowReferenceMetric T A (lowAffineInsertion p A σ hσ ξ)

private theorem metric_pair_aemeasurable
    {μ : Measure (E d)} {g h : E d → (E d →L[ℝ] E d)}
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) :
    AEMeasurable (fun x => coefficientFromFactors (g x) (h x)) μ := by
  have hpair := coefficientFromFactors_continuous.measurable.comp_aemeasurable (hg.prodMk hh)
  exact hpair

set_option maxHeartbeats 500000 in
/-- Measurability is proved on the actual set, without assuming a
measurable arbitrary extension of the original forward chart. -/
theorem lowReferenceMetric_aemeasurable_comp (T : MappedCell d)
    (A : E d ≃L[ℝ] E d) (f : E d → E d) (hf : Measurable f)
    {S : Set (E d)} (hS : MeasurableSet S)
    (hF : ContinuousOn (T.forward ∘ f) S) :
    AEMeasurable (fun ξ => lowReferenceMetric T A (f ξ)) (volume.restrict S) := by
  unfold lowReferenceMetric lowForwardFactor lowInverseFactor
  apply metric_pair_aemeasurable
  · have hm : Continuous (fun u : E d →L[ℝ] E d => u.comp A.symm.toContinuousLinearMap) :=
      continuous_id.clm_comp continuous_const
    exact hm.measurable.comp_aemeasurable
      ((measurable_fderiv ℝ T.forward).comp hf).aemeasurable
  · have hG := (measurable_fderiv ℝ T.inverse).comp_aemeasurable (hF.aemeasurable (μ := volume) hS)
    have hk : Continuous (fun u : E d →L[ℝ] E d => A.toContinuousLinearMap.comp u) :=
      continuous_const.clm_comp continuous_id
    exact hk.measurable.comp_aemeasurable hG

theorem lowReferenceMetric_uniform_bound (L : ℝ) (hL : 1≤L) :
    ∃ C : ℝ, 0<C ∧ ∀ T : MappedCell d, ClosedCellBiLipschitz T L →
      ∀ A : E d ≃L[ℝ] E d,
      ‖A.toContinuousLinearMap‖≤L → ‖A.symm.toContinuousLinearMap‖≤L →
      ∀ y∈interior T.refCell, T.forward y∈interior T.cell →
      ‖lowReferenceMetric T A y-ContinuousLinearMap.id ℝ (E d)‖≤C := by
  have hLp : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hB : 1≤L^2 := by nlinarith
  obtain ⟨J,hJ,hdet⟩ := exists_operatorDet_bound (d:=d) (L^2) hB
  refine ⟨J*(L^2)^2+1,by positivity,?_⟩
  intro T hT A hA hAi y hy hFy
  have hF : ‖fderiv ℝ T.forward y‖≤L :=
    norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hy)
      (closedCell_forward_lipschitz T hT)
  have hG := inverse_fderiv_norm_le T hT hFy
  have hM : ‖lowForwardFactor T A y‖≤L^2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [pow_two] using mul_le_mul hF hAi (norm_nonneg _) hLp.le)
  have hK : ‖lowInverseFactor T A y‖≤L^2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [pow_two] using mul_le_mul hA hG (norm_nonneg _) hLp.le)
  have hg : ‖(lowInverseFactor T A y).comp (lowInverseFactor T A y).adjoint‖≤(L^2)^2 :=
    (gramFactor_norm _).trans ((sq_le_sq₀ (norm_nonneg _) (sq_nonneg L)).mpr hK)
  have hb : ‖lowReferenceMetric T A y‖≤J*(L^2)^2 := by
    rw [lowReferenceMetric,coefficientFromFactors,norm_smul,Real.norm_eq_abs,abs_abs]
    exact mul_le_mul (hdet _ hM) hg (norm_nonneg _) hJ.le
  exact (norm_sub_le _ _).trans (add_le_add hb ContinuousLinearMap.norm_id_le)

/-- Every squared norm used later is genuinely integrable, including
after the actual canonical affine insertion. -/
theorem lowReferenceMetric_integrable_sq_comp (T : MappedCell d) {L : ℝ}
    (hL : 1≤L) (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (A : E d ≃L[ℝ] E d) (hA : ‖A.toContinuousLinearMap‖≤L)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L)
    (f : E d → E d) (hf : Measurable f) {S : Set (E d)}
    (hS : IsCompact S) (hfm : MapsTo f S (interior T.refCell))
    (hfc : ContinuousOn (T.forward ∘ f) S) :
    IntegrableOn (fun ξ => ‖lowReferenceMetric T A (f ξ)-
      ContinuousLinearMap.id ℝ (E d)‖^2) S volume := by
  obtain ⟨C,hC,hbound⟩ := lowReferenceMetric_uniform_bound (d:=d) L hL
  have hm := ((lowReferenceMetric_aemeasurable_comp T A f hf hS.measurableSet hfc).sub
    (aemeasurable_const (b := ContinuousLinearMap.id ℝ (E d)))).norm.pow_const (2:ℕ)
  have hi : IntegrableOn (fun _ : E d => C^2) S volume :=
    integrableOn_const hS.isBounded.measure_lt_top.ne
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS.measurableSet] with ξ hξ
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hC.le).mpr
    (hbound T hT A hA hAi (f ξ) (hfm hξ) (hF (hfm hξ)))

theorem inverseDeviationSquare_forward_integrable (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (A : E d ≃L[ℝ] E d) (hAi : ‖A.symm.toContinuousLinearMap‖≤L)
    {S : Set (E d)} (hS : IsCompact S) (hsub : S⊆interior T.refCell) :
    IntegrableOn (fun y => inverseDeviationSquare T A (T.forward y)) S volume := by
  have hm := (inverseDeviationSquare_measurable T A).comp_aemeasurable
    ((T.forwardCont.mono (hsub.trans interior_subset)).aemeasurable (μ := volume) hS.measurableSet)
  have hi : IntegrableOn (fun _ : E d => 4*(d:ℝ)*L^2) S volume :=
    integrableOn_const hS.isBounded.measure_lt_top.ne
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
  rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (inverseDeviationSquare_nonneg T A _)]
  exact inverseDeviationSquare_bound T hT A hAi (hF (hsub hy))

theorem lowMetric_memLp (T : MappedCell d) {L : ℝ}
    (hL : 1≤L) (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (p : E d) (A : E d ≃L[ℝ] E d) (hA : ‖A.toContinuousLinearMap‖≤L)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L) (σ : ℝ) (hσ : 0<σ)
    {Q : Set (E d)} (hQ : IsCompact Q)
    (hpatch : lowAffineInsertion p A σ hσ '' Q⊆interior T.refCell) :
    MemLp (fun ξ => lowMetricField T p A σ hσ ξ-ContinuousLinearMap.id ℝ (E d))
      2 (volume.restrict Q) := by
  letI : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQ.isBounded.measure_lt_top.ne
  have hmap : MapsTo (lowAffineInsertion p A σ hσ) Q (interior T.refCell) :=
    fun ξ hξ => hpatch ⟨ξ,hξ,rfl⟩
  have hfc : ContinuousOn (T.forward ∘ lowAffineInsertion p A σ hσ) Q :=
    T.forwardCont.comp (lowAffineInsertion p A σ hσ).toAffineMap.continuous_of_finiteDimensional.continuousOn
      (fun ξ hξ => interior_subset (hmap hξ))
  have hm := (lowReferenceMetric_aemeasurable_comp T A _
    (lowAffineInsertion p A σ hσ).toAffineMap.continuous_of_finiteDimensional.measurable
    hQ.measurableSet hfc).sub (aemeasurable_const (b := ContinuousLinearMap.id ℝ (E d)))
  obtain ⟨C,hC,hbound⟩ := lowReferenceMetric_uniform_bound (d:=d) L hL
  apply MemLp.of_bound hm.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hQ.measurableSet] with ξ hξ
  exact hbound T hT A hA hAi _ (hmap hξ) (hF (hmap hξ))

/-- Uniform pointwise-to-integral comparison on the actual reference
patch. Every physical inverse-derivative column is retained. -/
theorem lowReferenceMetric_sq_comparison_ae (L : ℝ) (hL : 1≤L) :
    ∃ C : ℝ, 0<C ∧ ∀ T : MappedCell d, ClosedCellBiLipschitz T L →
      MapsTo T.forward (interior T.refCell) (interior T.cell) →
      MapsTo T.inverse (interior T.cell) (interior T.refCell) →
      ∀ A : E d ≃L[ℝ] E d,
      ‖A.toContinuousLinearMap‖≤L → ‖A.symm.toContinuousLinearMap‖≤L →
      ∀ S : Set (E d), MeasurableSet S → S⊆interior T.refCell →
      ∀ᵐ y ∂volume.restrict S,
        ‖lowReferenceMetric T A y-ContinuousLinearMap.id ℝ (E d)‖^2≤
          C*inverseDeviationSquare T A (T.forward y) := by
  obtain ⟨C,hC,hcompare⟩ := exists_actualMetric_comparison (d:=d) L hL
  refine ⟨C^2*((d:ℝ)+1),by positivity,?_⟩
  intro T hT hF hG A hA hAi S hS hsub
  filter_upwards [lowFactors_actual_pair_ae T hT hF hG hS hsub] with y hy
  obtain ⟨D,hDF,hDG,hDn,hDin⟩ := hy
  obtain ⟨hMf,hKf⟩ := lowFactors_eq_actual_pair T A D hDF hDG
  have hb : ‖lowReferenceMetric T A y-ContinuousLinearMap.id ℝ (E d)‖≤
      C*‖fderiv ℝ T.inverse (T.forward y)-A.symm.toContinuousLinearMap‖ := by
    unfold lowReferenceMetric
    rw [hMf,hKf,hDG.fderiv]
    exact hcompare A D hA hAi hDn hDin
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mpr hb
  have hcols := operatorNorm_sq_le_full_columns
    (fderiv ℝ T.inverse (T.forward y)-A.symm.toContinuousLinearMap)
  calc
    _≤C^2*‖fderiv ℝ T.inverse (T.forward y)-A.symm.toContinuousLinearMap‖^2 := by
      simpa only [mul_pow] using hsq
    _≤C^2*((d:ℝ)*inverseDeviationSquare T A (T.forward y)) :=
      mul_le_mul_of_nonneg_left hcols (sq_nonneg C)
    _≤C^2*(((d:ℝ)+1)*inverseDeviationSquare T A (T.forward y)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith : (d:ℝ)≤(d:ℝ)+1)
          (inverseDeviationSquare_nonneg T A _)) (sq_nonneg C)
    _=(C^2*((d:ℝ)+1))*inverseDeviationSquare T A (T.forward y) := by ring

end RitzPk.Completion.Geometry.Host
