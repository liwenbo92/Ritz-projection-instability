import RitzPk.Completion.Core.InverseNeighborBallOscillation
import RitzPk.Completion.Core.InverseNeighborOverlap

/-!
# Uniform normalization of the actual full-Pk residual on its star

The physical all-mode inverse estimate is applied to each neighboring
polynomial.  One actual star error energy bounds all neighboring error
energies.  The lower size comparison and true volume upper bound yield
a uniform gradient bound D*(1+q), with q^2 equal to error/h^d in the
consumer.  The finite representative constant is discarded.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open CoordinateNecessity Geometry.Host Public CompatibleNodal
open scoped Classical BigOperators NNReal ENNReal Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def coordinateResidual (g : E d → ℝ) (a : Fin d) (x : E d) : ℝ := x a-g x

theorem coordinate_lipschitz (a : Fin d) : LipschitzWith 1 (fun x : E d => x a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs,PiLp.sub_apply] using!
    PolynomialNodal.coordinate_abs_le_norm (x-y) a

theorem coordinateRow_norm_le_one (a : Fin d) : ‖coordinateRow a‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [coordinateRow,PiLp.proj_apply,one_mul,Real.norm_eq_abs] using
    PolynomialNodal.coordinate_abs_le_norm x a

theorem coordinateResidual_lipschitz {g : E d → ℝ} {C : ℝ≥0}
    (hg : LipschitzWith C g) (a : Fin d) : LipschitzWith (1+C) (coordinateResidual g a) :=
  (coordinate_lipschitz a).sub hg

theorem representative_polynomial_derivative_ae
    (R : FixedRealization Ω) (i : Fin R.mesh.n)
    {g : E d → ℝ} {k : ℕ} (p : totalDegreeSpace d k)
    (he : EqOn g (physicalPull (R.mesh.T i) p.val) (R.mesh.T i).cell) :
    fderiv ℝ g =ᵐ[volume.restrict (R.mesh.T i).cell]
      fderiv ℝ (physicalPull (R.mesh.T i) p.val) :=
  derivative_ae_eq_of_eqOn_interior (ae_cell_interior R i) he

theorem gradient_energy_le_coordinateResidual
    {g : E d → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g)
    (a : Fin d) {S : Set (E d)} (hS : IsCompact S) :
    (∫ x in S,‖fderiv ℝ g x‖^2)≤
      2*(∫ x in S,‖fderiv ℝ (coordinateResidual g a) x‖^2)+2*(volume S).toReal := by
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS.measure_lt_top⟩
  have hi := lipschitz_derivative_sq_integrableOn_compact hg hS
  have hr := lipschitz_derivative_sq_integrableOn_compact (coordinateResidual_lipschitz hg a) hS
  have hpoint : ∀ᵐ x ∂volume.restrict S,‖fderiv ℝ g x‖^2≤
      2*‖fderiv ℝ (coordinateResidual g a) x‖^2+2 := by
    filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume))] with x hx
    have hder : fderiv ℝ (coordinateResidual g a) x=coordinateRow a-fderiv ℝ g x :=
      ((coordinateRow a).hasFDerivAt.sub hx.hasFDerivAt).fderiv
    have hrecover : fderiv ℝ g x=coordinateRow a-fderiv ℝ (coordinateResidual g a) x := by
      rw [hder]
      abel
    have hn : ‖fderiv ℝ g x‖≤1+‖fderiv ℝ (coordinateResidual g a) x‖ := by
      conv_lhs => rw [hrecover]
      exact (norm_sub_le _ _).trans (add_le_add (coordinateRow_norm_le_one a) le_rfl)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖fderiv ℝ (coordinateResidual g a) x‖-1)]
  calc
    _≤∫ x in S,2*‖fderiv ℝ (coordinateResidual g a) x‖^2+2 :=
      integral_mono_ae hi ((hr.const_mul 2).add (integrable_const 2)) hpoint
    _=_ := by
      rw [integral_add (hr.const_mul 2) (integrable_const 2),integral_const_mul]
      simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      ring

/-- The only energy input is the literal physical star residual
energy.  It is not a nodal or Poincare conclusion. -/
theorem exists_uniform_star_gradient_normalization
    (hd : 2≤d) (k : ℕ) {r R L Q : ℝ}
    (hr : 0<r) (hR : 0<R) (hL : 0<L) (hQ : 1≤Q) :
    ∃ D : ℝ,1≤D ∧ ∀ (Ω : TopologicalSpace.Opens (E d))
      (M : FixedRealization Ω) (t : Fin M.mesh.n),
      (∀ i,VertexNeighbors M.mesh t i → r≤physicalInradius (M.mesh.T i).refCell ∧
        diam (M.mesh.T i).refCell≤R) →
      (∀ i,VertexNeighbors M.mesh t i → diam (M.mesh.T t).cell/Q≤diam (M.mesh.T i).cell) →
      (∀ i,VertexNeighbors M.mesh t i → ∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
        diam (M.mesh.T i).cell*‖fderiv ℝ (M.mesh.T i).inverse x‖≤L) →
      ∀ (u : (M.mesh.pkStage k).V) (C : ℝ≥0) (g : E d → ℝ)
        (p : Fin M.mesh.n → totalDegreeSpace d k),
      LipschitzWith C g →
      (∀ i,EqOn g (physicalPull (M.mesh.T i) (p i).val) (M.mesh.T i).cell) →
      (∀ i,H01_gradient Ω (show H01 Ω from u.val) =ᵐ[volume.restrict (M.mesh.T i).cell]
        gradient (physicalPull (M.mesh.T i) (p i).val)) →
      ∀ (a : Fin d) (q : ℝ),0≤q →
      (∫ x in star M.mesh t,‖fderiv ℝ (coordinateResidual g a) x‖^2)
        ≤(diam (M.mesh.T t).cell)^d*q^2 →
      ∀ᵐ x ∂volume.restrict (star M.mesh t),
        ‖H01_gradient Ω (show H01 Ω from u.val) x‖≤D*(1+q) := by
  obtain ⟨A,hA,hpoly⟩ := exists_uniform_physical_gradient_square_bound hd k hr hR hL
  let V := diameterVolumeConstant d
  let D : ℝ := 1+2*A*(Q^d+V)
  have hA0 : 0≤A := zero_le_one.trans hA
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  have hV : 0≤V := diameterVolumeConstant_nonneg
  have hD : 1≤D := by
    have hterm : 0≤2*A*(Q^d+V) := by positivity
    dsimp only [D]
    linarith
  refine ⟨D,hD,?_⟩
  intro Ω M t href hsize hInv u C g p hg hmatch hp a q hq hE
  let h : ℝ := diam (M.mesh.T t).cell
  have hh : 0<h := Geometry.FixedChart.cell_diameter_pos (by omega) M.mesh t
  have hres := coordinateResidual_lipschitz hg a
  have hEint := lipschitz_derivative_sq_integrableOn_compact hres (star_compact M.mesh t)
  have hcell (i : StarCell M.mesh t) : ∀ᵐ x ∂volume.restrict (M.mesh.T i.val).cell,
      ‖H01_gradient Ω (show H01 Ω from u.val) x‖≤D*(1+q) := by
    let hi : ℝ := diam (M.mesh.T i.val).cell
    have hhi : 0<hi := Geometry.FixedChart.cell_diameter_pos (by omega) M.mesh i.val
    have hgder := representative_polynomial_derivative_ae M i.val (p i.val) (hmatch i.val)
    have hinverse := hpoly Ω M i.val (href i.val i.property).1 (href i.val i.property).2
      (hInv i.val i.property) (p i.val)
    have henergyEq : (∫ y in (M.mesh.T i.val).cell,
        ‖fderiv ℝ (physicalPull (M.mesh.T i.val) (p i.val).val) y‖^2)=
        ∫ y in (M.mesh.T i.val).cell,‖fderiv ℝ g y‖^2 := by
      apply integral_congr_ae
      filter_upwards [hgder] with y hy
      rw [hy]
    have hEcell : (∫ y in (M.mesh.T i.val).cell,
        ‖fderiv ℝ (coordinateResidual g a) y‖^2)≤h^d*q^2 := by
      exact (integral_mono_measure
        (Measure.restrict_mono_set volume (cell_subset_star M.mesh i.property))
        (Eventually.of_forall (fun y => sq_nonneg (‖fderiv ℝ (coordinateResidual g a) y‖)))
        hEint).trans hE
    have hvol := volume_le_diameter_power (M.mesh.T i.val).cell (M.mesh.T i.val).compactCell
      ((M.mesh.interiorsNonempty i.val).mono interior_subset) hhi
    have hEg : (∫ y in (M.mesh.T i.val).cell,‖fderiv ℝ g y‖^2)≤
        2*(h^d*q^2)+2*(V*hi^d) := by
      have he := gradient_energy_le_coordinateResidual hg a (M.mesh.T i.val).compactCell
      nlinarith
    have hsizepow : h^d≤Q^d*hi^d := by
      have hs := (div_le_iff₀ hQ0).mp (hsize i.val i.property)
      have hpw := pow_le_pow_left₀ hh.le hs d
      simpa only [mul_pow,mul_comm] using hpw
    have hratio : (h^d*q^2)/hi^d≤Q^d*q^2 := by
      apply (div_le_iff₀ (pow_pos hhi d)).mpr
      simpa only [mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_right hsizepow (sq_nonneg q)
    filter_upwards [hinverse,hp i.val] with x hx hpx
    rw [hpx]
    simp only [gradient,LinearIsometryEquiv.norm_map]
    rw [henergyEq] at hx
    have hsq : ‖fderiv ℝ (physicalPull (M.mesh.T i.val) (p i.val).val) x‖^2≤
        2*A*(Q^d*q^2)+2*A*V := by
      calc
        _≤(A/hi^d)*(2*(h^d*q^2)+2*(V*hi^d)) :=
          hx.trans (mul_le_mul_of_nonneg_left hEg (div_nonneg hA0 (pow_nonneg hhi.le d)))
        _=2*A*((h^d*q^2)/hi^d)+2*A*V := by
          field_simp [hhi.ne']
        _≤_ := add_le_add (mul_le_mul_of_nonneg_left hratio (by positivity)) le_rfl
    have hcap : 2*A*(Q^d*q^2)+2*A*V≤D*(1+q^2) := by
      have h0 : 0≤2*A*Q^d := by positivity
      have h1 : 0≤2*A*V*q^2 := by positivity
      dsimp only [D]
      nlinarith [sq_nonneg q]
    have hD0 : 0≤D := zero_le_one.trans hD
    have hroot : D*(1+q^2)≤(D*(1+q))^2 := by
      have hDsq : D≤D^2 := by nlinarith
      have hbase : 1+q^2≤(1+q)^2 := by nlinarith
      calc
        _≤D*(1+q)^2 := mul_le_mul_of_nonneg_left hbase hD0
        _≤D^2*(1+q)^2 := mul_le_mul_of_nonneg_right hDsq (sq_nonneg _)
        _=_ := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD0 (by linarith))).mp
      (hsq.trans (hcap.trans hroot))
  have hall : ∀ᵐ x ∂(volume : Measure (E d)),∀ i : StarCell M.mesh t,
      x∈(M.mesh.T i.val).cell → ‖H01_gradient Ω (show H01 Ω from u.val) x‖≤D*(1+q) :=
    ae_all_iff.mpr (fun i => (ae_restrict_iff' (M.mesh.T i.val).compactCell.measurableSet).mp (hcell i))
  filter_upwards [ae_restrict_of_ae hall,ae_restrict_mem (star_measurable M.mesh t)] with x hx hxstar
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxstar
  exact hx i hi

end RitzPk.Completion.InverseNeighbor
