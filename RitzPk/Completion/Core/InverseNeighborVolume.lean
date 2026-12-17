import RitzPk.Completion.Core.InverseNeighborPhysicalGradient

/-!
# Actual volume lower bounds from the inverse Jacobian

The fixed reference simplex has positive genuine Lebesgue measure.
Its whole-cell inverse change of variables and the actual determinant
bound force physical volume at least c h^d.  No Euclidean inverse
Lipschitz bound is inferred from the essential derivative, and no
physical inball is claimed from that hypothesis.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Geometry.Host CoordinateNecessity
open scoped Classical ENNReal NNReal Topology

variable {d : ℕ}

theorem reference_volume_le_inverseJacobian_bound
    (T : MappedCell d) {L K J : ℝ} (hT : ClosedCellBiLipschitz T L)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell,x∈interior T.cell)
    (hK : 0<K) (hJ : 0≤J)
    (hdet : ∀ A : E d →L[ℝ] E d,‖A‖≤K → |A.det|≤J*K^d)
    (hInv : ∀ᵐ x ∂volume.restrict T.cell,‖fderiv ℝ T.inverse x‖≤K) :
    (volume T.refCell).toReal≤J*K^d*(volume T.cell).toReal := by
  letI : IsFiniteMeasure (volume.restrict T.cell) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using T.compactCell.measure_lt_top⟩
  have hm : Measurable (fun x => |(fderiv ℝ T.inverse x).det|) :=
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ T.inverse)).abs
  have hb : ∀ᵐ x ∂volume.restrict T.cell,|(fderiv ℝ T.inverse x).det|≤J*K^d := by
    filter_upwards [hInv] with x hx
    exact hdet _ hx
  have hi : IntegrableOn (fun x => |(fderiv ℝ T.inverse x).det|) T.cell volume := by
    apply (integrable_const (J*K^d)).mono' hm.aestronglyMeasurable.restrict
    filter_upwards [hb] with x hx
    simpa only [Real.norm_eq_abs,abs_abs] using hx
  have hformula := inverse_integral_closedCell T hT hInt (fun _ : E d => (1:ℝ))
  simp only [smul_eq_mul,mul_one,integral_const,Measure.real,
    Measure.restrict_apply_univ,smul_eq_mul,mul_one] at hformula
  calc
    _ = ∫ x in T.cell,|(fderiv ℝ T.inverse x).det| := hformula
    _ ≤ ∫ _x in T.cell,J*K^d := integral_mono_ae hi (integrable_const _) hb
    _ = _ := by
      simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      ring

/-- P18 (2.5) for the actual original whole cell.  Only original
reference shape and essential inverse control enter the uniform c. -/
theorem exists_uniform_physical_volume_lower
    (hd : 0<d) {r R L : ℝ} (hr : 0<r) (hR : 0<R) (hL : 0<L) :
    ∃ c : ℝ,0<c ∧ ∀ (Ω : TopologicalSpace.Opens (E d))
      (M : FixedRealization Ω) (i : Fin M.mesh.n),
      r≤physicalInradius (M.mesh.T i).refCell →
      diam (M.mesh.T i).refCell≤R →
      (∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
        diam (M.mesh.T i).cell*‖fderiv ℝ (M.mesh.T i).inverse x‖≤L) →
      c*(diam (M.mesh.T i).cell)^d≤(volume (M.mesh.T i).cell).toReal := by
  let q := AffineSimplexNormalization.referenceBasis d
  obtain ⟨A,hA,hBasis⟩ := exists_reference_basis_uniform_bounds hd q hr hR
  let G : ℝ := A/(2*r)
  have hG : 0<G := by dsimp only [G]; positivity
  obtain ⟨J,hJ,hdet⟩ := exists_operatorDet_scaled_bound d
  let v : ℝ := (volume (affineBasisHull q)).toReal
  have hv : 0<v := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume (affineBasisHull_interior_nonempty q)).ne'
    (affineBasisHull_isCompact q).measure_lt_top.ne
  let c : ℝ := v/(J*(G*L)^d)
  have hc : 0<c := by dsimp only [c]; positivity
  refine ⟨c,hc,?_⟩
  intro Ω M i hrefRad hrefDiam hInv
  let T := M.mesh.T i
  let b := CompatibleNodal.referenceBasis M.mesh i
  let e := AffineSimplexNormalization.basisEquiv q b
  let N := referenceChart T q b
  let h : ℝ := diam T.cell
  have hh : 0<h := Geometry.FixedChart.cell_diameter_pos hd M.mesh i
  have href : affineBasisHull b=T.refCell := CompatibleNodal.referenceBasis_hull M.mesh i
  obtain ⟨he,hei⟩ := hBasis b (by rwa [href]) (by rwa [href])
  have hN : ClosedCellBiLipschitz N ((M.chartBound i)*(A*R+G+1)) :=
    reparametrize_closedCellBiLipschitz T (M.chartBiLipschitz i) e
      (mul_pos hA hR) hG he hei
  have hInt : ∀ᵐ x ∂volume.restrict T.cell,x∈interior T.cell :=
    CompatibleNodal.ae_cell_interior M i
  have hK : ∀ᵐ x ∂volume.restrict T.cell,‖fderiv ℝ T.inverse x‖≤L/h := by
    filter_upwards [hInv] with x hx
    exact (le_div_iff₀ hh).mpr (by simpa only [mul_comm,h,T] using hx)
  have hNK : ∀ᵐ x ∂volume.restrict N.cell,
      ‖fderiv ℝ N.inverse x‖≤G*L/h := by
    have hb := reparametrize_inverse_fderiv_bound T (M.chartBiLipschitz i) hInt e
      hG.le (div_pos hL hh).le hei hK
    simpa only [N,referenceChart,mul_div_assoc] using! hb
  have hmeasure := reference_volume_le_inverseJacobian_bound N hN hInt
    (by positivity : 0<G*L/h) hJ.le (hdet _ (by positivity)) hNK
  rw [referenceChart_refCell T q b href] at hmeasure
  change v≤J*(G*L/h)^d*(volume T.cell).toReal at hmeasure
  have hp : 0<h^d := pow_pos hh d
  have hscaled := mul_le_mul_of_nonneg_right hmeasure hp.le
  have he : (J*(G*L/h)^d*(volume T.cell).toReal)*h^d =
      (volume T.cell).toReal*(J*(G*L)^d) := by
    rw [div_pow]
    field_simp [hp.ne']
  rw [he] at hscaled
  have hcEq : c*(diam T.cell)^d = (v*h^d)/(J*(G*L)^d) := by
    dsimp only [c,h]
    ring
  rw [hcEq]
  exact (div_le_iff₀ (show 0<J*(G*L)^d by positivity)).mpr hscaled

end RitzPk.Completion.InverseNeighbor
