import RitzPk.Completion.Core.InverseNeighborNodal

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open CoordinateNecessity Geometry.Host Public CompatibleNodal
open scoped Classical BigOperators NNReal ENNReal

variable {d : ℕ}

theorem exists_uniform_scalar_star_coordinate_control
    (hd : 2≤d) (k : ℕ) (hk : 0<k) {r R L Q : ℝ}
    (hr : 0<r) (hR : 0<R) (hL : 0<L) (hQ : 1≤Q)
    (ε : ℝ) (hε : 0<ε) :
    ∃ A : ℝ,1≤A ∧ ∀ (Ω : TopologicalSpace.Opens (E d))
      (M : FixedRealization Ω) (t : Fin M.mesh.n),
      star M.mesh t⊆(Ω : Set (E d)) →
      (∀ i,VertexNeighbors M.mesh t i → r≤physicalInradius (M.mesh.T i).refCell ∧
        diam (M.mesh.T i).refCell≤R) →
      (∀ i,VertexNeighbors M.mesh t i → diam (M.mesh.T t).cell/Q≤diam (M.mesh.T i).cell) →
      (∀ i,VertexNeighbors M.mesh t i → ∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
        diam (M.mesh.T i).cell*‖fderiv ℝ (M.mesh.T i).inverse x‖≤L) →
      ∀ (u : (M.mesh.pkStage k).V) (C : ℝ≥0) (g : E d → ℝ)
        (p : Fin M.mesh.n → totalDegreeSpace d k),
      LipschitzWith C g →
      (H01_value Ω (show H01 Ω from u.val) : E d → ℝ) =ᵐ[volume] g →
      (∀ i,EqOn g (physicalPull (M.mesh.T i) (p i).val) (M.mesh.T i).cell) →
      (∀ i,H01_gradient Ω (show H01 Ω from u.val) =ᵐ[volume.restrict (M.mesh.T i).cell]
        gradient (physicalPull (M.mesh.T i) (p i).val)) →
      ∀ a : Fin d,
      gradientCost (M.mesh.T t).cell (scalarCoordinateResidual M.mesh k t a)≤
        ENNReal.ofReal ε*volume (M.mesh.T t).cell+
          ENNReal.ofReal A*gradientCost (star M.mesh t) (coordinateResidual g a) := by
  obtain ⟨K,hK,hNodal⟩ := exists_uniform_residualNodal_derivative_cap (d:=d) k hr hL
  have hK0 : 0≤K := zero_le_one.trans hK
  let δ : ℝ := min 1 (ε/(4*K^2+1))
  have hδ : 0<δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ1 : δ≤1 := min_le_left _ _
  have hδbudget : 4*K^2*δ^2≤ε := by
    have hb := (le_div_iff₀ (by positivity : 0<4*K^2+1)).mp (min_le_right 1 (ε/(4*K^2+1)))
    have hs : δ^2≤δ := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0≤4*K^2)
    exact hm.trans (by linarith only [hb,hδ])
  obtain ⟨B,hB,hgauge⟩ := exists_uniform_whole_cell_residual_gauge hd k hr hR hL hQ δ hδ
  have hB0 : 0≤B := zero_le_one.trans hB
  let V := diameterVolumeConstant d
  let A : ℝ := max 1 (2+4*K^2*B^2*V)
  have hA0 : 0≤A := zero_le_one.trans (le_max_left _ _)
  refine ⟨A,le_max_left _ _,?_⟩
  intro Ω M t hinside href hsize hInv u C g p hg hv hmatch hp a
  let h : ℝ := diam (M.mesh.T t).cell
  let E : ℝ := ∫ x in star M.mesh t,‖fderiv ℝ (coordinateResidual g a) x‖^2
  let v : ℝ := (volume (M.mesh.T t).cell).toReal
  let q : ℝ := Real.sqrt (E/h^d)
  have hh : 0<h := Geometry.FixedChart.cell_diameter_pos (by omega) M.mesh t
  have hE : 0≤E := integral_nonneg (fun _ => sq_nonneg _)
  have hq : 0≤q := Real.sqrt_nonneg _
  have hq2 : q^2=E/h^d := Real.sq_sqrt (div_nonneg hE (pow_nonneg hh.le d))
  have hEq : E=h^d*q^2 := by rw [hq2]; field_simp [hh.ne']
  obtain ⟨c,hc⟩ := hgauge Ω M t hinside href hsize hInv u C g p hg hv hmatch hp a q hq hEq.le
  have ht : VertexNeighbors M.mesh t t :=
    ⟨⟨0,Nat.zero_lt_succ d⟩,⟨0,Nat.zero_lt_succ d⟩,rfl⟩
  have hcap0 := hNodal Ω M t hh (href t ht).1 (hInv t ht) g a c
    (h*(δ+B*q)) (by positivity)
    (fun n => hc _ (PolynomialNodal.physicalNode_mem M.mesh t hk n))
  have hcap : ∀ᵐ x ∂volume.restrict (M.mesh.T t).cell,
      ‖fderiv ℝ (physicalPull (M.mesh.T t)
        (residualNodalPolynomial (k:=k) M.mesh t g a c).val) x‖≤K*(δ+B*q) := by
    filter_upwards [hcap0] with x hx
    apply hx.trans_eq
    change K*(h*(δ+B*q))/h = K*(δ+B*q)
    rw [mul_comm h,← mul_assoc,mul_div_cancel_right₀ _ hh.ne']
  have htriangle := scalar_coordinate_energy_of_nodal_cap M t hk hg a c (p t) (hmatch t)
    (by positivity : 0≤K*(δ+B*q)) hcap
  have hresCost : gradientCost (star M.mesh t) (coordinateResidual g a)=ENNReal.ofReal E :=
    gradientCost_eq_ofReal_integral (lipschitz_derivative_sq_integrableOn_compact
      (coordinateResidual_lipschitz hg a) (star_compact M.mesh t))
  have hvolId : volume (M.mesh.T t).cell=ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal (M.mesh.T t).compactCell.measure_lt_top.ne).symm
  have hvol : v≤V*h^d := volume_le_diameter_power (M.mesh.T t).cell
    (M.mesh.T t).compactCell ((M.mesh.interiorsNonempty t).mono interior_subset) hh
  have hqvol : q^2*v≤V*E := by
    calc
      _≤q^2*(V*h^d) := mul_le_mul_of_nonneg_left hvol (sq_nonneg q)
      _=V*E := by rw [hEq]; ring
  have hv0 : 0≤v := ENNReal.toReal_nonneg
  have hsquare : (δ+B*q)^2≤2*δ^2+2*B^2*q^2 := by
    linarith only [sq_nonneg (δ-B*q)]
  have hreal : 2*E+(2*(K*(δ+B*q))^2)*v≤ε*v+A*E := by
    calc
      _=2*E+2*K^2*(δ+B*q)^2*v := by ring
      _≤2*E+2*K^2*(2*δ^2+2*B^2*q^2)*v :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsquare (by positivity)) hv0)
      _=(4*K^2*δ^2)*v+2*E+(4*K^2*B^2)*(q^2*v) := by ring
      _≤ε*v+2*E+(4*K^2*B^2)*(V*E) := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hδbudget hv0) le_rfl)
        (mul_le_mul_of_nonneg_left hqvol (by positivity))
      _=ε*v+(2+4*K^2*B^2*V)*E := by ring
      _≤_ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
  calc
    _≤2*gradientCost (M.mesh.T t).cell (coordinateResidual g a)+
        ENNReal.ofReal (2*(K*(δ+B*q))^2)*volume (M.mesh.T t).cell := htriangle
    _≤2*gradientCost (star M.mesh t) (coordinateResidual g a)+
        ENNReal.ofReal (2*(K*(δ+B*q))^2)*volume (M.mesh.T t).cell :=
      add_le_add (mul_le_mul_right
        (lintegral_mono_set (central_subset_star M.mesh t)) _) le_rfl
    _=ENNReal.ofReal (2*E+(2*(K*(δ+B*q))^2)*v) := by
      rw [hresCost,hvolId,ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(K*(δ+B*q))^2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      norm_num
    _≤ENNReal.ofReal (ε*v+A*E) := ENNReal.ofReal_mono hreal
    _=ENNReal.ofReal ε*volume (M.mesh.T t).cell+
        ENNReal.ofReal A*gradientCost (star M.mesh t) (coordinateResidual g a) := by
      rw [hresCost,hvolId,ENNReal.ofReal_add (mul_nonneg hε.le hv0) (by positivity),
        ENNReal.ofReal_mul hε.le,ENNReal.ofReal_mul (zero_le_one.trans (le_max_left _ _))]

end RitzPk.Completion.InverseNeighbor
