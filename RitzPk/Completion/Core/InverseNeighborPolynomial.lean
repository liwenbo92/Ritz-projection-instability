import RitzPk.Completion.Core.InverseNeighborJacobian
import RitzPk.Completion.Core.CoordinateNecessityNormalization
import RitzPk.Completion.Geometry.HostLowMetricIntegral

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open Geometry.Host CoordinateNecessity
open scoped Classical ENNReal NNReal Topology

variable {d k : ℕ}

/-- All nonconstant degree-k modes are controlled.  The only kernel
is the ordinary one-dimensional constant kernel already removed in
the established fixed-reference energy argument. -/
theorem exists_polynomial_gradient_L1_bound
    (S : Set (E d)) (hS : IsCompact S) (hne : (interior S).Nonempty)
    (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : totalDegreeSpace d k, ∀ x ∈ S,
      ‖fderiv ℝ p.val x‖ ≤ C*(∫ y in S,‖fderiv ℝ p.val y‖) := by
  obtain ⟨A,hA,hbound⟩ := exists_polynomial_gradient_energy_bound S hS hne k
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨A^2,by nlinarith,?_⟩
  intro p x hx
  have hc := ((totalDegree_contDiff p.property).continuous_fderiv (by simp)).norm
  obtain ⟨z,hz,hmax⟩ := hS.exists_isMaxOn (hne.mono interior_subset) hc.continuousOn
  let m : ℝ := ‖fderiv ℝ p.val z‖
  let I : ℝ := ∫ y in S,‖fderiv ℝ p.val y‖
  let E : ℝ := ∫ y in S,‖fderiv ℝ p.val y‖^2
  have hm : 0 ≤ m := norm_nonneg _
  have hI : 0 ≤ I := integral_nonneg (fun _ => norm_nonneg _)
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hmaxI : E ≤ m*I := by
    calc
      _ ≤ ∫ y in S,m*‖fderiv ℝ p.val y‖ := by
        apply integral_mono_ae
          ((hc.pow 2).continuousOn.integrableOn_compact hS)
          ((hc.continuousOn.integrableOn_compact hS).const_mul m)
        filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
        have h := mul_le_mul_of_nonneg_right (hmax hy) (norm_nonneg (fderiv ℝ p.val y))
        simpa only [pow_two,Pi.mul_apply,m] using! h
      _ = _ := integral_const_mul _ _
  have hmq : m^2 ≤ A^2*E := by
    have h := pow_le_pow_left₀ hm (hbound p z hz) 2
    simpa only [mul_pow,Real.sq_sqrt hE,E,m] using h
  have hmI : m ≤ A^2*I := by
    by_cases hm0 : m=0
    · rw [hm0]
      exact mul_nonneg (sq_nonneg _) hI
    · have hmp : 0<m := lt_of_le_of_ne hm (Ne.symm hm0)
      have h := hmq.trans (mul_le_mul_of_nonneg_left hmaxI (sq_nonneg A))
      nlinarith
  exact (hmax hx).trans hmI

/-- A scalar integral proof of Cauchy--Schwarz specialized to the
nonnegative gradient norm.  It needs no guessed analytic oracle API. -/
theorem integral_square_le_measure_mul
    {S : Set (E d)} (hS : MeasurableSet S) (hfinite : volume S ≠ ⊤)
    {f : E d → ℝ} (hf : IntegrableOn f S volume)
    (hf2 : IntegrableOn (fun x => f x^2) S volume) :
    (∫ x in S,f x)^2 ≤ (volume S).toReal*(∫ x in S,f x^2) := by
  let v : ℝ := (volume S).toReal
  let I : ℝ := ∫ x in S,f x
  let energyIntegral : ℝ := ∫ x in S,f x^2
  by_cases hv0 : volume S=0
  · have hz : volume.restrict S=0 := Measure.restrict_eq_zero.mpr hv0
    simp only [hz,hv0,integral_zero_measure,zero_pow (by norm_num : (2:ℕ)≠0),
      ENNReal.toReal_zero,mul_zero,le_refl]
  · have hv : 0<v := ENNReal.toReal_pos hv0 hfinite
    letI : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hfinite⟩
    have hnonneg : 0 ≤ ∫ x in S,(f x-I/v)^2 := integral_nonneg (fun _ => sq_nonneg _)
    have hexpand : (∫ x in S,(f x-I/v)^2) = energyIntegral-2*(I/v)*I+(I/v)^2*v := by
      have he (x : E d) : (f x-I/v)^2 = f x^2-(2*(I/v))*f x+(I/v)^2 := by ring
      simp_rw [he]
      erw [integral_add (hf2.sub (hf.const_mul _)) (integrable_const _),
        integral_sub hf2 (hf.const_mul _),integral_const_mul]
      simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      dsimp only [energyIntegral,I,v]
      ring
    rw [hexpand] at hnonneg
    have he : v*(energyIntegral-2*(I/v)*I+(I/v)^2*v) = v*energyIntegral-I^2 := by
      field_simp [hv.ne']
      ring
    have h := mul_nonneg hv.le hnonneg
    rw [he] at h
    exact sub_nonneg.mp h

/-- Physical L-infinity/L1 control.  The chart has the fixed reference
carrier S, but its nonlinear forward map has no uniform bound. -/
theorem physical_gradient_L1_bound
    (S : Set (E d)) (hS : IsCompact S) (hne : (interior S).Nonempty)
    (hconv : Convex ℝ S) (hd : 2≤d) (k : ℕ) :
    ∃ A : ℝ, 1≤A ∧ ∀ (T : MappedCell d) (L : ℝ),
      ClosedCellBiLipschitz T L → T.refCell=S →
      (∀ᵐ x ∂volume.restrict T.cell,x∈interior T.cell) →
      ∀ K : ℝ,0<K →
      (∀ᵐ x ∂volume.restrict T.cell,‖fderiv ℝ T.inverse x‖≤K) →
      ∀ p : totalDegreeSpace d k,
      ∀ᵐ x ∂volume.restrict T.cell,
        ‖fderiv ℝ (physicalPull T p.val) x‖ ≤
          A*K^d*(∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖) := by
  obtain ⟨P,hP,hpolynomial⟩ := exists_polynomial_gradient_L1_bound S hS hne k
  obtain ⟨C,hC,hcofactor⟩ := exists_operatorCofactor_bound hd
  let A : ℝ := P*C
  have hP0 : 0≤P := zero_le_one.trans hP
  have hC0 : 0≤C := zero_le_one.trans hC
  refine ⟨A,one_le_mul_of_one_le_of_one_le hP hC,?_⟩
  intro T L hT href hInt K hK hInv p
  have hcT : Convex ℝ T.refCell := href.symm ▸ hconv
  have hL1 := polynomial_reference_gradient_L1_le T hT hcT hInt hK.le hC0 hcofactor hInv p
  have hI : 0≤∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖ :=
    integral_nonneg (fun _ => norm_nonneg _)
  filter_upwards [polynomialPull_fderiv_ae T hT hInt p,hInv,
    ae_restrict_mem T.compactCell.measurableSet] with x hx hBx hxc
  rw [hx]
  calc
    _ ≤ ‖fderiv ℝ p.val (T.inverse x)‖*‖fderiv ℝ T.inverse x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (P*(∫ y in T.refCell,‖fderiv ℝ p.val y‖))*K := by
      apply mul_le_mul
      · simpa only [href] using hpolynomial p (T.inverse x) (href ▸ T.mapsInverse hxc)
      · exact hBx
      · exact norm_nonneg _
      · exact mul_nonneg hP0 (integral_nonneg (fun _ => norm_nonneg _))
    _ ≤ (P*(C*K^(d-1)*(∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖)))*K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 hP0) hK.le
    _ = _ := by
      have he : d=(d-1)+1 := by omega
      rw [show K^d=K^(d-1)*K by conv_lhs => rw [he, pow_succ]]
      dsimp only [A]
      ring

/-- Squared L-infinity/L2 control on the same physical cell.  The
volume has not been replaced by a reference measure or fake Jacobian. -/
theorem physical_gradient_square_bound
    (S : Set (E d)) (hS : IsCompact S) (hne : (interior S).Nonempty)
    (hconv : Convex ℝ S) (hd : 2≤d) (k : ℕ) :
    ∃ A : ℝ,1≤A ∧ ∀ (T : MappedCell d) (L : ℝ),
      ClosedCellBiLipschitz T L → T.refCell=S →
      (∀ᵐ x ∂volume.restrict T.cell,x∈interior T.cell) →
      ∀ K : ℝ,0<K →
      (∀ᵐ x ∂volume.restrict T.cell,‖fderiv ℝ T.inverse x‖≤K) →
      ∀ p : totalDegreeSpace d k,
      ∀ᵐ x ∂volume.restrict T.cell,
        ‖fderiv ℝ (physicalPull T p.val) x‖^2 ≤
          A*K^(2*d)*(volume T.cell).toReal*
            (∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖^2) := by
  obtain ⟨C,hC,hbound⟩ := physical_gradient_L1_bound S hS hne hconv hd k
  have hC0 : 0≤C := zero_le_one.trans hC
  refine ⟨C^2,by nlinarith,?_⟩
  intro T L hT href hInt K hK hInv p
  have hcT : Convex ℝ T.refCell := href.symm ▸ hconv
  have hnorm := polynomialPull_gradient_norm_integrable T hT hcT hInt p
  obtain ⟨P,hP⟩ := polynomial_lipschitzOn_compact_convex T.refCell
    (chart_ref_compact T) hcT p
  have hnorm2 := lipschitzOn_derivative_sq_integrableOn_of_ae_interior
    T.compactCell hInt (physicalPull_lipschitzOn T (closedCell_inverse_lipschitz T hT) hP)
  have hCS := integral_square_le_measure_mul T.compactCell.measurableSet
    T.compactCell.measure_lt_top.ne hnorm hnorm2
  filter_upwards [hbound T L hT href hInt K hK hInv p] with x hx
  calc
    _ ≤ (C*K^d*(∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = C^2*K^(2*d)*(∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖)^2 := by
      rw [mul_pow,mul_pow,← pow_mul,Nat.mul_comm d 2]
    _ ≤ C^2*K^(2*d)*((volume T.cell).toReal*
        (∫ y in T.cell,‖fderiv ℝ (physicalPull T p.val) y‖^2)) :=
      mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = _ := by ring

end RitzPk.Completion.InverseNeighbor
