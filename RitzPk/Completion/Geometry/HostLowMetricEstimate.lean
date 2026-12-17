import RitzPk.Completion.Geometry.HostLowMetricIntegral

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped BigOperators ENNReal Topology

variable {d : ℕ}

/-- The L2 norm identity for an arbitrary normed codomain and measure.
The scalar norm function supplies the genuine real Hilbert-space step. -/
theorem norm_toLp_two_sq_integral {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] {μ : Measure α} {f : α → V} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2=∫ x,‖f x‖^2 ∂μ := by
  have hn : ‖hf.toLp f‖=‖hf.norm.toLp (fun x => ‖f x‖)‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm]
  rw [hn,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.norm.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq,norm_norm]

/-- Squared metric error from the actual local inverse-derivative
moment. The patch is the actual affine image of the same canonical Q. -/
theorem exists_lowMetric_sq_bound (L R C₀ : ℝ) (hL : 1≤L)
    (hR : 0<R) (hC₀ : 0<C₀) :
    ∃ C : ℝ, 0<C ∧ ∀ T : MappedCell d, ClosedCellBiLipschitz T L →
      MapsTo T.forward (interior T.refCell) (interior T.cell) →
      MapsTo T.inverse (interior T.cell) (interior T.refCell) →
      ∀ center x₀ p : E d, ∀ A : E d ≃L[ℝ] E d,
      ‖A.toContinuousLinearMap‖≤L → ‖A.symm.toContinuousLinearMap‖≤L →
      ∀ r : ℝ, 0<r → ∀ σ : ℝ, ∀ hσ : 0<σ, σ*C₀=r →
      ∀ η : ℝ, ∀ Q : Set (E d), IsCompact Q →
      lowAffineInsertion p A σ hσ '' Q⊆interior T.refCell →
      T.forward '' (lowAffineInsertion p A σ hσ '' Q)⊆ball x₀ r →
      ball x₀ r⊆interior T.cell →
      (volume (ball (0:E d) r)).toReal⁻¹ *
        (∫ x in ball x₀ r,inverseDeviationSquare T A x)≤
          η^2/(volume (ball center R)).toReal →
      (∫ ξ in Q,‖lowMetricField T p A σ hσ ξ-
        ContinuousLinearMap.id ℝ (E d)‖^2)≤C*η^2 := by
  obtain ⟨C₁,hC₁,hcompare⟩ := lowReferenceMetric_sq_comparison_ae (d:=d) L hL
  obtain ⟨J,hJ,hdet⟩ := exists_operatorDet_bound (d:=d) L hL
  let V := (volume (ball (0:E d) R)).toReal
  let V₁ := (volume (ball (0:E d) 1)).toReal
  have hV : 0<V := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0,mem_ball_self hR⟩).ne'
    isBounded_ball.measure_lt_top.ne
  let B := C₁*J^2*C₀^d*V₁/V
  have hB : 0≤B := by
    dsimp [B,V₁]
    positivity
  refine ⟨B+1,by positivity,?_⟩
  intro T hT hF hG center x₀ p A hA hAi r hr σ hσ hscale η Q hQ hpatch himage hball hmoment
  let S := lowAffineInsertion p A σ hσ '' Q
  have hS : IsCompact S := hQ.image
    (lowAffineInsertion p A σ hσ).toAffineMap.continuous_of_finiteDimensional
  have hiError : IntegrableOn (fun y => ‖lowReferenceMetric T A y-
      ContinuousLinearMap.id ℝ (E d)‖^2) S volume := by
    simpa only [id_eq,Function.comp_id] using
      lowReferenceMetric_integrable_sq_comp T hL hT hF A hA hAi
        id measurable_id hS hpatch
        (T.forwardCont.mono (hpatch.trans interior_subset))
  have hiMoment := inverseDeviationSquare_forward_integrable T hT hF A hAi hS hpatch
  have hfirst : (∫ y in S,‖lowReferenceMetric T A y-
      ContinuousLinearMap.id ℝ (E d)‖^2)≤
        C₁*(∫ y in S,inverseDeviationSquare T A (T.forward y)) := by
    calc
      _≤∫ y in S,C₁*inverseDeviationSquare T A (T.forward y) :=
        integral_mono_ae hiError (hiMoment.const_mul C₁)
          (hcompare T hT hF hG A hA hAi S hS.measurableSet hpatch)
      _=_ := integral_const_mul _ _
  have hsecond := inverseDeviationSquare_reference_bound T hT hF hJ.le hdet A hAi
    hS hpatch x₀ r himage hball
  let Vᵣ := (volume (ball (0:E d) r)).toReal
  have hVᵣ : 0<Vᵣ := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0,mem_ball_self hr⟩).ne'
    isBounded_ball.measure_lt_top.ne
  have hm : (∫ x in ball x₀ r,inverseDeviationSquare T A x)/Vᵣ≤η^2/V := by
    simpa only [Vᵣ,V,ball_volume_center,div_eq_mul_inv,mul_comm] using hmoment
  have hthird : (∫ x in ball x₀ r,inverseDeviationSquare T A x)≤Vᵣ*(η^2/V) := by
    simpa only [mul_comm] using (div_le_iff₀ hVᵣ).mp hm
  have hpatchBound : (∫ y in S,‖lowReferenceMetric T A y-
      ContinuousLinearMap.id ℝ (E d)‖^2)≤C₁*J*Vᵣ*(η^2/V) := by
    calc
      _≤C₁*(J*(∫ x in ball x₀ r,inverseDeviationSquare T A x)) :=
        hfirst.trans (mul_le_mul_of_nonneg_left hsecond hC₁.le)
      _≤C₁*(J*(Vᵣ*(η^2/V))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hthird hJ.le) hC₁.le
      _=_ := by ring
  let Err := ∫ ξ in Q,‖lowMetricField T p A σ hσ ξ-
    ContinuousLinearMap.id ℝ (E d)‖^2
  have hAffine : (∫ y in S,‖lowReferenceMetric T A y-
      ContinuousLinearMap.id ℝ (E d)‖^2)=
        |(σ • A.symm.toContinuousLinearMap).det| * Err :=
    lowAffineInsertion_integral_image p A σ hσ hQ.measurableSet _
  have hmult := mul_le_mul_of_nonneg_left hpatchBound (abs_nonneg A.toContinuousLinearMap.det)
  have hleft : |A.toContinuousLinearMap.det| *
      (∫ y in S,‖lowReferenceMetric T A y-ContinuousLinearMap.id ℝ (E d)‖^2)=σ^d*Err := by
    rw [hAffine]
    calc
      _=(|(σ • A.symm.toContinuousLinearMap).det| * |A.toContinuousLinearMap.det|)*Err := by ring
      _=_ := by rw [lowAffineInsertion_absDet_mul A hσ]
  rw [hleft] at hmult
  have hscaled : σ^d*Err≤C₁*J^2*Vᵣ*(η^2/V) := by
    calc
      _≤|A.toContinuousLinearMap.det| * (C₁*J*Vᵣ*(η^2/V)) := hmult
      _≤J*(C₁*J*Vᵣ*(η^2/V)) := mul_le_mul_of_nonneg_right
        (hdet _ hA) (by positivity)
      _=_ := by ring
  have hpower : Vᵣ=σ^d*C₀^d*V₁ := by
    dsimp [Vᵣ,V₁]
    rw [ball_volume_scale hr,← hscale,mul_pow]
  have hcancel : Err≤B*η^2 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hσ d)).mp
    calc
      _≤C₁*J^2*Vᵣ*(η^2/V) := hscaled
      _=σ^d*(B*η^2) := by rw [hpower]; dsimp [B]; ring
  exact hcancel.trans (mul_le_mul_of_nonneg_right (by linarith : B≤B+1) (sq_nonneg η))

/-- Actual MemLp and norm estimate, with all constants before chart,
radius and canonical input. It is directly consumable by the canonical
signal and arbitrary free-probe metric perturbation estimates. -/
theorem exists_lowMetric_L2_bound (L R C₀ : ℝ) (hL : 1≤L)
    (hR : 0<R) (hC₀ : 0<C₀) :
    ∃ C : ℝ, 0<C ∧ ∀ T : MappedCell d, ClosedCellBiLipschitz T L →
      MapsTo T.forward (interior T.refCell) (interior T.cell) →
      MapsTo T.inverse (interior T.cell) (interior T.refCell) →
      ∀ center x₀ p : E d, ∀ A : E d ≃L[ℝ] E d,
      ‖A.toContinuousLinearMap‖≤L → ‖A.symm.toContinuousLinearMap‖≤L →
      ∀ r : ℝ, 0<r → ∀ σ : ℝ, ∀ hσ : 0<σ, σ*C₀=r →
      ∀ η : ℝ, 0≤η → ∀ Q : Set (E d), IsCompact Q →
      lowAffineInsertion p A σ hσ '' Q⊆interior T.refCell →
      T.forward '' (lowAffineInsertion p A σ hσ '' Q)⊆ball x₀ r →
      ball x₀ r⊆interior T.cell →
      (volume (ball (0:E d) r)).toReal⁻¹ *
        (∫ x in ball x₀ r,inverseDeviationSquare T A x)≤
          η^2/(volume (ball center R)).toReal →
      ∃ hB : MemLp (fun ξ => lowMetricField T p A σ hσ ξ-
          ContinuousLinearMap.id ℝ (E d)) 2 (volume.restrict Q),
        ‖hB.toLp (fun ξ => lowMetricField T p A σ hσ ξ-
          ContinuousLinearMap.id ℝ (E d))‖≤C*η := by
  obtain ⟨C,hC,hbound⟩ := exists_lowMetric_sq_bound (d:=d) L R C₀ hL hR hC₀
  refine ⟨C+1,by positivity,?_⟩
  intro T hT hF hG center x₀ p A hA hAi r hr σ hσ hscale η hη Q hQ hpatch himage hball hmoment
  let hB := lowMetric_memLp T hL hT hF p A hA hAi σ hσ hQ hpatch
  refine ⟨hB,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity : 0≤C+1) hη)).mp
  rw [norm_toLp_two_sq_integral hB,mul_pow]
  exact (hbound T hT hF hG center x₀ p A hA hAi r hr σ hσ hscale η Q hQ
    hpatch himage hball hmoment).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C] : C≤(C+1)^2) (sq_nonneg η))

end RitzPk.Completion.Geometry.Host
