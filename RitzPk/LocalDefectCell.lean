import RitzPk.LocalDefectStar
import RitzPk.Completion.Core.InverseNeighborNodal

/-! Turn the single cell gauge into a coordinate gradient bound, retaining
the free smoothing scale. Constants are uniform over the full polynomial
space and depend only on the listed local controls. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Completion Completion.CoordinateNecessity Completion.Geometry.Host
open Completion.Public Completion.CompatibleNodal Completion.InverseNeighbor
open scoped Classical BigOperators NNReal ENNReal Distributions

variable {d : ℕ}

/-- Algebraic form of the smoothing-scale split. -/
theorem cell_budget {e q v V G τ A : ℝ} (he : 0 ≤ e) (hv : 0 ≤ v) (hV : 0 ≤ V)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hA : A = 2 + 4*G^2*(1+V))
    (hqv : q^2*v ≤ V*e) :
    2*e+(2*(G*(τ^2+q/τ^d))^2)*v ≤ (A*τ^4)*v+(A/(τ^d)^2)*e := by
  have hpow : 0 < (τ^d)^2 := by positivity
  have hpow1 : (τ^d)^2 ≤ 1 := pow_le_one₀ (pow_nonneg hτ.le _) (pow_le_one₀ hτ.le hτ1)
  have hscale : e ≤ e/(τ^d)^2 :=
    (le_div_iff₀ hpow).mpr ((mul_le_mul_of_nonneg_left hpow1 he).trans_eq (mul_one _))
  have hq : (q/τ^d)^2*v ≤ V*(e/(τ^d)^2) := by
    rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hqv hpow.le
  have hs : (τ^2+q/τ^d)^2 ≤ 2*τ^4 + 2*(q/τ^d)^2 := by
    linarith only [sq_nonneg (τ^2-q/τ^d)]
  have h₁ : 4*G^2 ≤ A := by rw [hA]; nlinarith [mul_nonneg (sq_nonneg G) hV]
  have h₂ : 2+4*G^2*V ≤ A := by rw [hA]; nlinarith [sq_nonneg G]
  calc
    _ = 2*e+(2*G^2*(τ^2+q/τ^d)^2)*v := by ring
    _ ≤ 2*(e/(τ^d)^2)+(2*G^2*(2*τ^4+2*(q/τ^d)^2))*v := by gcongr
    _ = 4*G^2*(τ^4*v)+2*(e/(τ^d)^2)+4*G^2*((q/τ^d)^2*v) := by ring
    _ ≤ A*(τ^4*v)+2*(e/(τ^d)^2)+4*G^2*(V*(e/(τ^d)^2)) := by gcongr
    _ = (A*τ^4)*v+(2+4*G^2*V)*(e/(τ^d)^2) := by ring
    _ ≤ (A*τ^4)*v+A*(e/(τ^d)^2) := by gcongr
    _ = _ := by ring

theorem exists_scalar_defect_bound
    (hd : 2≤d) (k : ℕ) (hk : 0<k) {r R L Q : ℝ}
    (hr : 0<r) (hR : 0<R) (hL : 0<L) (hQ : 1≤Q)
    :
    ∃ A : ℝ,1≤A ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ (Ω : TopologicalSpace.Opens (E d))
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
        ENNReal.ofReal (A*τ^4)*volume (M.mesh.T t).cell+
          ENNReal.ofReal (A/(τ^d)^2)*gradientCost (star M.mesh t) (coordinateResidual g a) := by
  obtain ⟨K,hK,hNodal⟩ := exists_uniform_residualNodal_derivative_cap (d:=d) k hr hL
  have hK0 : 0≤K := zero_le_one.trans hK
  obtain ⟨B,hB,hgauge⟩ := exists_whole_cell_gauge hd k hr hR hL hQ
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let V := diameterVolumeConstant d
  have hV : 0 ≤ V := diameterVolumeConstant_nonneg
  let A := 2 + 4*(K*B)^2*(1+V)
  have hA : 1 ≤ A := le_trans (by norm_num : (1:ℝ) ≤ 2) (le_add_of_nonneg_right (by positivity))
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨A,hA,?_⟩
  intro τ hτ hτ1 Ω M t hinside href hsize hInv u C g p hg hv hmatch hp a
  let h : ℝ := diam (M.mesh.T t).cell
  let E : ℝ := ∫ x in star M.mesh t,‖fderiv ℝ (coordinateResidual g a) x‖^2
  let v : ℝ := (volume (M.mesh.T t).cell).toReal
  let q : ℝ := Real.sqrt (E/h^d)
  have hh : 0<h := Geometry.FixedChart.cell_diameter_pos (by omega) M.mesh t
  have hE : 0≤E := integral_nonneg (fun _ => sq_nonneg _)
  have hq : 0≤q := Real.sqrt_nonneg _
  have hq2 : q^2=E/h^d := Real.sq_sqrt (div_nonneg hE (pow_nonneg hh.le d))
  have hEq : E=h^d*q^2 := by rw [hq2]; field_simp [hh.ne']
  obtain ⟨c,hc⟩ := hgauge τ hτ hτ1 Ω M t hinside href hsize hInv u C g p hg hv hmatch hp a q hq hEq.le
  have ht : VertexNeighbors M.mesh t t :=
    ⟨⟨0,Nat.zero_lt_succ d⟩,⟨0,Nat.zero_lt_succ d⟩,rfl⟩
  have hcap0 := hNodal Ω M t hh (href t ht).1 (hInv t ht) g a c
    (h*(B*(τ^2+q/τ^d))) (by positivity)
    (fun n => hc _ (PolynomialNodal.physicalNode_mem M.mesh t hk n))
  have hcap : ∀ᵐ x ∂volume.restrict (M.mesh.T t).cell,
      ‖fderiv ℝ (physicalPull (M.mesh.T t)
        (residualNodalPolynomial (k:=k) M.mesh t g a c).val) x‖≤K*(B*(τ^2+q/τ^d)) := by
    filter_upwards [hcap0] with x hx
    apply hx.trans_eq
    change K*(h*(B*(τ^2+q/τ^d)))/h = K*(B*(τ^2+q/τ^d))
    rw [mul_comm h,← mul_assoc,mul_div_cancel_right₀ _ hh.ne']
  have htriangle := scalar_coordinate_energy_of_nodal_cap M t hk hg a c (p t) (hmatch t)
    (by positivity : 0≤K*(B*(τ^2+q/τ^d))) hcap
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
  have hreal : 2*E+(2*(K*(B*(τ^2+q/τ^d)))^2)*v ≤ (A*τ^4)*v+(A/(τ^d)^2)*E := by
    rw [← mul_assoc K B]
    exact cell_budget hE hv0 hV hτ hτ1 rfl hqvol
  calc
    _≤2*gradientCost (M.mesh.T t).cell (coordinateResidual g a)+
        ENNReal.ofReal (2*(K*(B*(τ^2+q/τ^d)))^2)*volume (M.mesh.T t).cell := htriangle
    _≤2*gradientCost (star M.mesh t) (coordinateResidual g a)+
        ENNReal.ofReal (2*(K*(B*(τ^2+q/τ^d)))^2)*volume (M.mesh.T t).cell :=
      add_le_add (mul_le_mul_right
        (lintegral_mono_set (central_subset_star M.mesh t)) _) le_rfl
    _=ENNReal.ofReal (2*E+(2*(K*(B*(τ^2+q/τ^d)))^2)*v) := by
      rw [hresCost,hvolId,ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(K*(B*(τ^2+q/τ^d)))^2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      norm_num
    _ ≤ ENNReal.ofReal ((A*τ^4)*v+(A/(τ^d)^2)*E) := ENNReal.ofReal_mono hreal
    _ = ENNReal.ofReal (A*τ^4)*volume (M.mesh.T t).cell+
        ENNReal.ofReal (A/(τ^d)^2)*gradientCost (star M.mesh t) (coordinateResidual g a) := by
      rw [hresCost,hvolId,ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ A*τ^4),
        ENNReal.ofReal_mul (by positivity : 0 ≤ A/(τ^d)^2)]

end RitzPk.LocalDefect
