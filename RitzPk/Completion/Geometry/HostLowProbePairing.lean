import RitzPk.Completion.Geometry.HostLowProbeMatching
import RitzPk.Completion.Geometry.HostCanonicalPhysicalPairing
import RitzPk.Completion.Geometry.HostCanonicalMetricReaction

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal BigOperators Topology

variable {d k : ℕ} {D Q : TopologicalSpace.Opens (E d)}

/-- A pointwise equality on the true host interior gives the actual
classical-gradient identity there, independent of behavior outside the
closed cell. No extension of the nonlinear chart is differentiated. -/
theorem gradient_eq_chartPush_of_eqOn (T : MappedCell d)
    {f g : E d → ℝ} (he : EqOn (compactChartPush T f) g T.cell)
    {x : E d} (hx : x∈interior T.cell) :
    gradient (compactChartPush T f) x=gradient g x := by
  have hh : compactChartPush T f =ᶠ[𝓝 x] g := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact he hy
  simp only [gradient,hh.fderiv_eq]

/-- Only the DUAL is required compactly supported in S. The first scalar
reference field is an arbitrary global Lipschitz extension of a free
probe, and is never placed in H01. All scalar factors apply to the entire
actual physical dual. -/
theorem freeProbe_pair_compactDual_reference
    {M : MappedMesh D} {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree)
    (T : MappedCell d) {L : ℝ} (hT : ClosedCellBiLipschitz T L)
    (hConvex : Convex ℝ T.refCell)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (hD : interior T.cell⊆(D : Set (E d)))
    {S U : Set (E d)} (hS : MeasurableSet S) (hsub : S⊆interior T.refCell)
    (hU : IsOpen U) (hphysical : T.forward '' S⊆U)
    {f z g : E d → ℝ} {Cf Cz Cg : ℝ≥0}
    (hf : LipschitzWith Cf f) (hz : LipschitzWith Cz z) (hg : LipschitzWith Cg g)
    (hzs : HasCompactSupport z) (hzin : tsupport z⊆S)
    (hpush : EqOn (compactChartPush T f) g T.cell)
    (hgrad : (v.gradient : E d → E d) =ᵐ[volume.restrict U] gradient g)
    (c : ℝ) (Z : H01 D)
    (hZ : (H01_value D Z : E d → ℝ) =ᵐ[volume]
      (fun x => c*compactChartPush T z x)) :
    IntegrableOn (referenceCompactPair T f z) S volume ∧
      freeMappedPair v Z=c*∫ y in S,referenceCompactPair T f z y := by
  have hzref : tsupport z⊆interior T.refCell := hzin.trans hsub
  let Z₀ := compactChartH01 T hT hF hz hzs hzref D hD
  have hzLip := compactChartPush_lipschitz T hT hF hz hzref
  have hzComp := compactChartPush_compact T hzs hzref
  have hzD := (compactChartPush_support_interior T hF hzs hzref).trans hD
  have hzValue : (H01_value D Z₀ : E d → ℝ) =ᵐ[volume] compactChartPush T z :=
    compactChartH01_value_ae T hT hF hz hzs hzref D hD
  have hzGrad : (H01_gradient D Z₀ : E d → E d) =ᵐ[volume] gradient (compactChartPush T z) :=
    compactSourceH01_gradient_ae hzLip hzComp D hzD
  have hZeq : Z=c • Z₀ := by
    apply H01_value_injective D
    apply Lp.ext
    have hc : (H01_value D (c • Z₀) : E d → ℝ) =ᵐ[volume]
        (fun x => c*compactChartPush T z x) := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (H01_value D Z₀),hzValue] with x hx hy
      rw [hx,Pi.smul_apply,hy,smul_eq_mul]
    exact hZ.trans hc.symm
  have hsupport : tsupport (compactChartPush T z)⊆T.forward '' S :=
    (compactChartPush_support T hzs hzref).trans (image_mono hzin)
  have hzero (x : E d) (hx : x∉T.forward '' S) : gradient (compactChartPush T z) x=0 := by
    simp only [gradient,fderiv_of_notMem_tsupport ℝ (fun hs => hx (hsupport hs)),map_zero]
  have himageD : T.forward '' S⊆(D : Set (E d)) := by
    rintro _ ⟨y,hy,rfl⟩
    exact hD (hF (hsub hy))
  have hrestrictedD : (∫ x in (D : Set (E d)),
      inner ℝ (v.gradient x) (gradient (compactChartPush T z) x))=
      ∫ x : E d,inner ℝ (v.gradient x) (gradient (compactChartPush T z) x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hzero x (fun hs => hx (himageD hs)),inner_zero_right]
  have hreplace : (∫ x : E d,inner ℝ (v.gradient x) (gradient (compactChartPush T z) x))=
      ∫ x : E d,inner ℝ (gradient g x) (gradient (compactChartPush T z) x) := by
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hgrad] with x hx
    by_cases hxU : x∈U
    · rw [hx hxU]
    · rw [hzero x (fun hs => hxU (hphysical hs))]
      simp only [inner_zero_right]
  have hrestrictedS : (∫ x in T.forward '' S,
      inner ℝ (gradient g x) (gradient (compactChartPush T z) x))=
      ∫ x : E d,inner ℝ (gradient g x) (gradient (compactChartPush T z) x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hzero x hx,inner_zero_right]
  have hfpull := (closedCell_ae_forward T hT (ae_restrict_of_ae
    ((ae_restrict_iff' isOpen_interior.measurableSet).mp
      (compactChartPush_gradient_ae T hT hf)))).filter_mono
        (ae_mono (Measure.restrict_mono_set volume (hsub.trans interior_subset)))
  have hzpull := (closedCell_ae_forward T hT (ae_restrict_of_ae
    ((ae_restrict_iff' isOpen_interior.measurableSet).mp
      (compactChartPush_gradient_ae T hT hz)))).filter_mono
        (ae_mono (Measure.restrict_mono_set volume (hsub.trans interior_subset)))
  have hcanonical : (∫ x in T.forward '' S,
      inner ℝ (gradient g x) (gradient (compactChartPush T z) x))=
      ∫ y in S,referenceCompactPair T f z y := by
    rw [closedCell_integral_image T hT hConvex hS (hsub.trans interior_subset)]
    apply integral_congr_ae
    filter_upwards [hfpull,hzpull,ae_restrict_mem hS] with y hfy hzy hy
    rw [← gradient_eq_chartPush_of_eqOn T hpush (hF (hsub hy)),
      hfy (hF (hsub hy)),hzy (hF (hsub hy)),
      T.leftInverse (interior_subset (hsub hy)),smul_eq_mul]
    rfl
  refine ⟨referenceCompactPair_integrable T hT hF hf hz hS hsub,?_⟩
  rw [hZeq]
  have hscale : freeMappedPair v (c • Z₀)=c*∫ x in (D : Set (E d)),
      inner ℝ (v.gradient x) (gradient (compactChartPush T z) x) := by
    change (∫ x in (D : Set (E d)),inner ℝ (v.gradient x) (H01_gradient D (c • Z₀) x))=_
    rw [map_smul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (H01_gradient D Z₀)),
      ae_restrict_of_ae hzGrad] with x hx hy
    rw [hx,Pi.smul_apply,hy,real_inner_smul_right]
  rw [hscale,hrestrictedD,hreplace,← hrestrictedS,hcanonical]

/-- Exact cancellation for the same entire canonical H01 dual and the
same physical free probe. The original physical coefficient is retained,
including the actual DF, DG, A and both Jacobians. -/
theorem freeProbe_pair_inserted_normalized (hd : 2≤d)
    {M : MappedMesh D} {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree)
    (T : MappedCell d) {L : ℝ} (hT : ClosedCellBiLipschitz T L)
    (hConvex : Convex ℝ T.refCell)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (hD : interior T.cell⊆(D : Set (E d)))
    (a : E d) (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ)
    (hQ : IsCompact (closure (Q : Set (E d))))
    (hpatch : lowAffineInsertion a A σ hσ '' closure (Q : Set (E d))⊆interior T.refCell)
    {U : Set (E d)} (hU : IsOpen U)
    (hphysical : (T.forward ∘ lowAffineInsertion a A σ hσ) '' closure (Q : Set (E d))⊆U)
    (z : H01 Q) {f g zrep : E d → ℝ} {Cf Cg Cz : ℝ≥0}
    (hf : LipschitzWith Cf f) (hg : LipschitzWith Cg g) (hz : LipschitzWith Cz zrep)
    (hzs : HasCompactSupport zrep) (hzin : tsupport zrep⊆closure (Q : Set (E d)))
    (hzvalue : (H01_value Q z : E d → ℝ) =ᵐ[volume] zrep)
    (hpush : EqOn (compactChartPush T (affineCompactPull a A σ hσ f)) g T.cell)
    (hgrad : (v.gradient : E d → E d) =ᵐ[volume.restrict U] gradient g)
    (Z : H01 D)
    (hZ : (H01_value D Z : E d → ℝ) =ᵐ[volume]
      (fun x => (σ^(d-2))⁻¹*compactChartPush T (affineCompactPull a A σ hσ zrep) x)) :
    freeMappedPair v Z=∫ ξ in (Q : Set (E d)),
      inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (H01_gradient Q z ξ) := by
  let I := lowAffineInsertion a A σ hσ
  let S := I '' closure (Q : Set (E d))
  have hS : IsCompact S := hQ.image I.toAffineMap.continuous_of_finiteDimensional
  have hphysical' : T.forward '' S⊆U := by
    simpa only [S,Set.image_image,Function.comp_def,I] using hphysical
  have hzin' : tsupport (affineCompactPull a A σ hσ zrep)⊆S :=
    (affineCompactPull_support a A σ hσ zrep).trans (image_mono hzin)
  have hpair := (freeProbe_pair_compactDual_reference v T hT hConvex hF hD
    hS.measurableSet hpatch hU hphysical'
    (affineCompactPull_lipschitz a A σ hσ hf)
    (affineCompactPull_lipschitz a A σ hσ hz) hg
    (affineCompactPull_compact a A σ hσ hzs) hzin' hpush hgrad
    (σ^(d-2))⁻¹ Z hZ).2
  have hzgrad := H01_gradient_eq_compactRepresentative z hz hzs hzvalue
  have hclosure : (∫ ξ in closure (Q : Set (E d)),
      inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (gradient zrep ξ))=
      ∫ ξ in (Q : Set (E d)),
        inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (gradient zrep ξ) := by
    have hzout : ∀ᵐ ξ ∂(volume : Measure (E d)), ξ∉(Q : Set (E d)) → gradient zrep ξ=0 := by
      filter_upwards [hzgrad,(H01_zero_outside Q z.property).2] with ξ hξ hzξ hξQ
      exact hξ.symm.trans (hzξ hξQ)
    have hcl : (∫ ξ in closure (Q : Set (E d)),
        inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (gradient zrep ξ))=
        ∫ ξ : E d,inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (gradient zrep ξ) := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hzout] with ξ hξ hξcl
      rw [hξ (fun hq => hξcl (subset_closure hq)),inner_zero_right]
    have hq : (∫ ξ in (Q : Set (E d)),
        inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (gradient zrep ξ))=
        ∫ ξ : E d,inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (gradient zrep ξ) := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hzout] with ξ hξ hξQ
      rw [hξ hξQ,inner_zero_right]
    exact hcl.trans hq.symm
  calc
    freeMappedPair v Z=(σ^(d-2))⁻¹*∫ y in S,
        referenceCompactPair T (affineCompactPull a A σ hσ f)
          (affineCompactPull a A σ hσ zrep) y := hpair
    _=(σ^(d-2))⁻¹*(|(σ • A.symm.toContinuousLinearMap).det| *
        ∫ ξ in closure (Q : Set (E d)),
          referenceCompactPair T (affineCompactPull a A σ hσ f)
            (affineCompactPull a A σ hσ zrep) (I ξ)) := by
      rw [lowAffineInsertion_integral_image a A σ hσ isClosed_closure.measurableSet]
    _=(σ^(d-2))⁻¹*∫ ξ in closure (Q : Set (E d)),
        |(σ • A.symm.toContinuousLinearMap).det| *
          referenceCompactPair T (affineCompactPull a A σ hσ f)
            (affineCompactPull a A σ hσ zrep) (I ξ) := by rw [integral_const_mul]
    _=(σ^(d-2))⁻¹*∫ ξ in closure (Q : Set (E d)),
        σ^(d-2)*inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (gradient zrep ξ) := by
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae (inserted_referenceCompactPair_ae hd T a A σ hσ hf hz))
    _=∫ ξ in closure (Q : Set (E d)),
        inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (gradient zrep ξ) := by
      rw [integral_const_mul,← mul_assoc,inv_mul_cancel₀ (pow_pos hσ (d-2)).ne',one_mul]
    _=∫ ξ in (Q : Set (E d)),
        inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (gradient zrep ξ) := hclosure
    _=_ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hzgrad] with ξ hξ
      rw [hξ]

end RitzPk.Completion.Geometry.Host
