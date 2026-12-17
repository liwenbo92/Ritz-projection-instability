import RitzPk.Completion.Core.CompatibleNodalError
import RitzPk.Completion.Core.H01RepresentativeError
import RitzPk.Completion.Public.SuppliedApproximationData
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.WeightedApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric MeasureTheory Filter CompatibleNodal
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def valueError (M : MappedMesh Ω) (f : E d → ℝ) (x : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖CompatibleNodal.interpolant M f x-f x‖^2)

def gradientError (M : MappedMesh Ω) (f : E d → ℝ) (x : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖gradient (CompatibleNodal.interpolant M f) x-gradient f x‖^2)

def errorEnergy (M : MappedMesh Ω) (f : E d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, valueError M f x) + ∫⁻ x, gradientError M f x

def badDensity (M : MappedMesh Ω) (K : Set (E d)) (x : E d) : ℝ≥0∞ :=
  ∑ i ∈ exceptionalCells M, (K ∩ (M.T i).cell).indicator
    (fun y => ENNReal.ofReal (1+(diam (M.T i).cell)^2*‖fderiv ℝ (M.T i).inverse y‖^2)) x

theorem badDensity_measurable (M : MappedMesh Ω) (K : Set (E d))
    (hK : MeasurableSet K) : Measurable (badDensity M K) := by
  apply Finset.measurable_sum
  intro i hi
  exact (ENNReal.continuous_ofReal.measurable.comp
    (measurable_const.add (measurable_const.mul
      ((measurable_fderiv ℝ (M.T i).inverse).norm.pow_const 2)))).indicator
        (hK.inter (M.T i).compactCell.measurableSet)

theorem badDensity_lintegral (B : MappedCatalogue Ω) (j : ℕ)
    (K : Set (E d)) (hK : MeasurableSet K) :
    (∫⁻ x, badDensity (B.realization j).mesh K x) = weightedBadVolume B j K := by
  unfold badDensity weightedBadVolume
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    exact lintegral_indicator (hK.inter ((B.realization j).mesh.T i).compactCell.measurableSet) _
  · intro i hi
    exact (ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.add (measurable_const.mul
        ((measurable_fderiv ℝ ((B.realization j).mesh.T i).inverse).norm.pow_const 2)))).indicator
          (hK.inter ((B.realization j).mesh.T i).compactCell.measurableSet)

theorem individual_badDensity_le (M : MappedMesh Ω) (K : Set (E d))
    (i : Fin M.n) (hi : ¬ M.WholeMapAffine i) {x : E d}
    (hxK : x ∈ K) (hx : x ∈ (M.T i).cell) :
    ENNReal.ofReal (1+(diam (M.T i).cell)^2*‖fderiv ℝ (M.T i).inverse x‖^2) ≤
      badDensity M K x := by
  have hmem : i ∈ exceptionalCells M := by simp only [exceptionalCells,Finset.mem_filter,Finset.mem_univ,true_and]; exact hi
  have h := Finset.single_le_sum (fun j _ => bot_le : ∀ j ∈ exceptionalCells M,
    (0 : ℝ≥0∞) ≤ (K ∩ (M.T j).cell).indicator
      (fun y => ENNReal.ofReal (1+(diam (M.T j).cell)^2*‖fderiv ℝ (M.T j).inverse y‖^2)) x) hmem
  simpa only [Set.indicator_of_mem (show x ∈ K ∩ (M.T i).cell from ⟨hxK,hx⟩)] using! h

theorem gradient_zero_off_tsupport {f : E d → ℝ} {x : E d}
    (hx : x ∉ tsupport f) : gradient f x = 0 := by
  simp only [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero]

theorem valueError_le (R : FixedRealization Ω) {f : E d → ℝ}
    {L : ℝ≥0} (hf : LipschitzWith L f) (K : Set (E d))
    (hKΩ : K ⊆ (Ω : Set (E d))) (hfK : tsupport f ⊆ K)
    (hstar : ∀ (i : Fin R.mesh.n) (a : Fin (d+1)),
      f (physicalVertex R.mesh i a) ≠ 0 → (R.mesh.T i).cell ⊆ K)
    {H : ℝ} (hH : 0 ≤ H) (hdiam : ∀ i, diam (R.mesh.T i).cell ≤ H) :
    ∀ x, valueError R.mesh f x ≤ K.indicator
      (fun _ => ENNReal.ofReal ((L : ℝ)^2*H^2)) x := by
  intro x
  by_cases hxK : x ∈ K
  · rw [Set.indicator_of_mem hxK]
    have hxClosure := subset_closure (hKΩ hxK)
    rw [R.mesh.cover] at hxClosure
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxClosure
    have hval : ‖CompatibleNodal.interpolant R.mesh f x-f x‖ ≤ (L : ℝ)*H := by
      rw [interpolant_on_cell R f i hi]
      exact (piece_value_error R.mesh i hf hi).trans
        (mul_le_mul_of_nonneg_left (hdiam i) L.coe_nonneg)
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hval
  · have hI := interpolant_zero_outside R f K hstar hxK
    have hf₀ := image_eq_zero_of_notMem_tsupport (fun h => hxK (hfK h))
    simp only [valueError,Pi.zero_apply,hI,hf₀,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
      ENNReal.ofReal_zero,Set.indicator_of_notMem hxK,le_refl]

/-- Each point is charged to one actual cell. Good-cell costs use one
physical indicator of K, so no number-of-cells factor is introduced. -/
theorem gradientError_le_ae (R : FixedRealization Ω) {f : E d → ℝ}
    {L C Γ : ℝ≥0} (hf : LipschitzWith L f) (hfD : Differentiable ℝ f)
    (hC : LipschitzWith C (fderiv ℝ f)) (hshape : R.mesh.ShapeBound Γ)
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ (i : Fin R.mesh.n) (a : Fin (d+1)),
      f (physicalVertex R.mesh i a) ≠ 0 → (R.mesh.T i).cell ⊆ K)
    {H r : ℝ} (hH : 0 ≤ H) (hr : 0 < r)
    (hdiam : ∀ i, diam (R.mesh.T i).cell ≤ H)
    (hball : ∀ i, r ≤ physicalInradius (R.mesh.T i).refCell) :
    ∀ᵐ x ∂volume, gradientError R.mesh f x ≤
      K.indicator (fun _ => ENNReal.ofReal ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H)^2)) x +
      ENNReal.ofReal (2*(L : ℝ)^2*(1+(((d+1 : ℕ) : ℝ)/r)^2))*badDensity R.mesh K x := by
  have hgood : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x ∈ (R.mesh.T i).cell → R.mesh.WholeMapAffine i →
        ‖gradient (CompatibleNodal.interpolant R.mesh f) x-gradient f x‖ ≤
          ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · have h := (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
        (ae_interpolant_gradient_error_affine R i ha hshape hfD hC (hdiam i))
      exact h.mono (fun _ hx hcell _ => hx hcell)
    · exact Eventually.of_forall (fun _ _ h => (ha h).elim)
  have hbad : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x ∈ (R.mesh.T i).cell →
        ‖gradient (CompatibleNodal.interpolant R.mesh f) x-gradient f x‖^2 ≤
          (2*(L : ℝ)^2*(1+(((d+1 : ℕ) : ℝ)/r)^2))*
            (1+(diam (R.mesh.T i).cell)^2*‖fderiv ℝ (R.mesh.T i).inverse x‖^2) :=
    fun i => (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
      (ae_interpolant_gradient_error_weighted R i hf hr (hball i))
  filter_upwards [ae_all_iff.mpr hgood,ae_all_iff.mpr hbad] with x hxgood hxbad
  by_cases hxK : x ∈ K
  · have hxClosure := subset_closure (hKΩ hxK)
    rw [R.mesh.cover] at hxClosure
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxClosure
    by_cases ha : R.mesh.WholeMapAffine i
    · apply (show gradientError R.mesh f x ≤ K.indicator
        (fun _ => ENNReal.ofReal ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H)^2)) x from ?_).trans
        (le_add_of_nonneg_right bot_le)
      rw [Set.indicator_of_mem hxK]
      exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hxgood i hi ha))
    · have hw := ENNReal.ofReal_le_ofReal (hxbad i hi)
      rw [ENNReal.ofReal_mul (by positivity)] at hw
      exact (hw.trans (mul_le_mul_left' (individual_badDensity_le R.mesh K i ha hxK hi) _)).trans
        (le_add_of_nonneg_left bot_le)
  · have hIsupp := interpolant_tsupport_subset R f K hstar hK.isClosed
    have hI₀ := gradient_zero_off_tsupport (fun h => hxK (hIsupp h))
    have hf₀ := gradient_zero_off_tsupport (fun h => hxK (hfK h))
    simp only [gradientError,hI₀,hf₀,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
      ENNReal.ofReal_zero]
    exact bot_le

theorem errorEnergy_le (B : MappedCatalogue Ω) (j : ℕ)
    (φ : TestFunction Ω ℝ ⊤) {L C : ℝ≥0}
    (hL : LipschitzWith L (φ : E d → ℝ))
    (hC : LipschitzWith C (fderiv ℝ (φ : E d → ℝ)))
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d)))
    (hφK : tsupport (φ : E d → ℝ) ⊆ K)
    (hstar : ∀ (i : Fin (B.realization j).mesh.n) (a : Fin (d+1)),
      φ (physicalVertex (B.realization j).mesh i a) ≠ 0 →
        ((B.realization j).mesh.T i).cell ⊆ K)
    {H r : ℝ} (hH : 0 ≤ H) (hr : 0 < r)
    (hdiam : ∀ i, diam ((B.realization j).mesh.T i).cell ≤ H)
    (hball : ∀ i, r ≤ physicalInradius ((B.realization j).mesh.T i).refCell) :
    errorEnergy (B.realization j).mesh φ ≤
      ENNReal.ofReal ((L : ℝ)^2*H^2)*volume K +
      ENNReal.ofReal ((((d+1 : ℕ) : ℝ)*B.shape*(C : ℝ)*H)^2)*volume K +
      ENNReal.ofReal (2*(L : ℝ)^2*(1+(((d+1 : ℕ) : ℝ)/r)^2))*weightedBadVolume B j K := by
  let R := B.realization j
  let Γ : ℝ≥0 := ⟨B.shape,B.shape_pos.le⟩
  have hval := lintegral_mono (μ := volume) (valueError_le R hL K hKΩ hφK hstar hH hdiam)
  have hgrad := lintegral_mono_ae (gradientError_le_ae R hL
    (φ.contDiff.differentiable (by simp)) hC (Γ := Γ) (B.shapes j)
    K hK hKΩ hφK hstar hH hr hdiam hball)
  have hconst (a : ℝ≥0∞) :
      (∫⁻ x, K.indicator (fun _ : E d => a) x) = a*volume K := by
    rw [lintegral_indicator hK.measurableSet,lintegral_const,Measure.restrict_apply_univ]
  rw [hconst] at hval
  rw [lintegral_add_left (measurable_const.indicator hK.measurableSet),
    hconst,lintegral_const_mul _ (badDensity_measurable R.mesh K hK.measurableSet),
    badDensity_lintegral B j K hK.measurableSet] at hgrad
  simpa only [errorEnergy,add_assoc,Γ,R] using! add_le_add hval hgrad

/-- A genuine L2 representative identity. The nonnegative integral is
obtained from an integrable square, never from an undefined integral. -/
theorem L2_ofReal_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (v : Lp F 2 (volume : Measure (E d))) :
    ENNReal.ofReal (‖v‖^2) = ∫⁻ x, ENNReal.ofReal (‖v x‖^2) := by
  exact L2_representative_square v

theorem H01_error_le_energy (M : MappedMesh Ω) (φ : TestFunction Ω ℝ ⊤)
    (u : (M.pkStage 1).V)
    (hu : (H01_value Ω (show H01 Ω from u.val) : E d → ℝ) =ᵐ[volume] CompatibleNodal.interpolant M φ)
    (hDu : (H01_gradient Ω (show H01 Ω from u.val) : E d → E d) =ᵐ[volume]
      gradient (CompatibleNodal.interpolant M φ)) :
    ENNReal.ofReal (‖H01_test Ω φ-(show H01 Ω from u.val)‖^2) ≤ errorEnergy M φ := by
  exact H01_error_le_representative_energy φ u.val (CompatibleNodal.interpolant M φ) hu hDu

/-- The literal full Pk inclusion used after an actual P1 approximant is
constructed; no operator monotonicity claim is made. -/
theorem mappedP1_le_Pk (M : MappedMesh Ω) (k : ℕ) (hk : 1 ≤ k) :
    (M.pkStage 1).V ≤ (M.pkStage k).V := by
  intro u hu
  apply (mem_fullMappedP_iff Ω (fun _ : Fin M.n => k) M.T u).mpr
  intro i
  obtain ⟨c,hc⟩ := (mem_fullMappedP_iff Ω (fun _ : Fin M.n => 1) M.T u).mp hu i
  obtain ⟨c',hc'⟩ := totalDegreeSpace_mono hk (show evalPolynomial c ∈ totalDegreeSpace d 1 from ⟨c,rfl⟩)
  refine ⟨c',?_⟩
  change evalPolynomial c' = evalPolynomial c at hc'
  simpa only [MappedCell.physicalPolynomial,hc'] using! hc

/-- The complete all-later weighted M13 density producer. Constants and
the support enlargement are selected for one fixed smooth test before
the supplied index is sent to infinity. The final full-space inclusion
is valid separately for every k >= 1. -/
theorem allLaterDensity_of_weighted (B : MappedCatalogue Ω)
    (k : ℕ) (hk : 1 ≤ k) (fine : CatalogueFine B)
    (reference : UniformReferenceGeometry B) (bad : VanishingWeightedBadVolume B) :
    AllLaterDensity B k := by
  apply allLater_H01Approximation_of_tests Ω (fun j => ((B.realization j).mesh.pkStage k).V)
  intro φ ε hε
  obtain ⟨r,R,hr,hR,href⟩ := reference
  obtain ⟨δ,hδ,hK,hKΩ⟩ := compact_test_support_enlargement Ω φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hφK : tsupport (φ : E d → ℝ) ⊆ K := self_subset_cthickening _
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have htestOrder : ContDiff ℝ 2 (φ : E d → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hD : ContDiff ℝ 1 (fderiv ℝ (φ : E d → ℝ)) :=
    htestOrder.fderiv_right (by norm_num)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv ℝ) hD one_ne_zero
  let H (j : ℕ) : ℝ := max (B.realization j).mesh.maxDiameter 0
  let A : ℝ := ((d+1 : ℕ) : ℝ)*B.shape*(C : ℝ)
  let W : ℝ := 2*(L : ℝ)^2*(1+(((d+1 : ℕ) : ℝ)/r)^2)
  let bound (j : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal ((L : ℝ)^2*(H j)^2)*volume K +
    ENNReal.ofReal ((A*H j)^2)*volume K +
    ENNReal.ofReal W*weightedBadVolume B j K
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self] using fine.max
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hb : Tendsto bound atTop (𝓝 0) := by
    have hv₀ : Tendsto (fun j => ENNReal.ofReal ((L : ℝ)^2*(H j)^2)) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((hH.pow 2).const_mul ((L : ℝ)^2))
    have hg₀ : Tendsto (fun j => ENNReal.ofReal ((A*H j)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((hH.const_mul A).pow 2)
    have hv := ENNReal.Tendsto.mul_const (b:=volume K) hv₀ (Or.inr hK.measure_lt_top.ne)
    have hg := ENNReal.Tendsto.mul_const (b:=volume K) hg₀ (Or.inr hK.measure_lt_top.ne)
    have hw := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal W) (bad K hK hKΩ)
      (Or.inr ENNReal.ofReal_ne_top)
    simpa only [bound,zero_mul,mul_zero,zero_add] using! (hv.add hg).add hw
  have hεsq : (0 : ℝ≥0∞) < ENNReal.ofReal (ε^2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  filter_upwards [fine.eventually (gt_mem_nhds hδ),hb.eventually (gt_mem_nhds hεsq)]
    with j hj hbound
  have hstar : ∀ (i : Fin (B.realization j).mesh.n) (a : Fin (d+1)),
      φ (physicalVertex (B.realization j).mesh i a) ≠ 0 →
        ((B.realization j).mesh.T i).cell ⊆ K :=
    fun i a ha => active_cell_subset_thickening (B.realization j).mesh φ hj.le i a ha
  obtain ⟨u,hu,hDu⟩ := exists_fullMappedPk_interpolant (B.realization j) φ K hstar
    1 le_rfl hK hKΩ
  let v : ((B.realization j).mesh.pkStage k).V :=
    ⟨(show H01 Ω from u.val),mappedP1_le_Pk (B.realization j).mesh k hk u.property⟩
  refine ⟨v,?_⟩
  have hdiam : ∀ i, diam ((B.realization j).mesh.T i).cell ≤ H j := fun i =>
    (cell_diameter_le_maximum (B.realization j).mesh i).trans (le_max_left _ _)
  have henergy := errorEnergy_le B j φ hL hC K hK hKΩ hφK hstar
    (le_max_right _ _) hr hdiam (fun i => (href j i).1)
  have hsquared : ENNReal.ofReal (‖H01_test Ω φ-(show H01 Ω from u.val)‖^2) < ENNReal.ofReal (ε^2) :=
    (H01_error_le_energy (B.realization j).mesh φ u hu hDu).trans_lt
      (henergy.trans_lt hbound)
  have hreal : ‖H01_test Ω φ-(show H01 Ω from u.val)‖^2 < ε^2 :=
    (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hsquared
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hreal

end RitzPk.Completion.Public.WeightedApproximation
