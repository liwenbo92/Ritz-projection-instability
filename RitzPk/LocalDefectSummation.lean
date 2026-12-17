import RitzPk.LocalDefectCell
import RitzPk.Completion.Core.InverseNeighborSummation

/-! Bounded vertex-star overlap sums the quantitative estimates on the same
mesh for all competitors. The right hand side retains the physical gradient
error without a graph norm enlargement. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Completion Completion.CoordinateNecessity Completion.Geometry.Host
open Completion.Public Completion.CompatibleNodal Completion.InverseNeighbor
open scoped Classical BigOperators NNReal ENNReal Distributions

variable {d : ℕ}

theorem exists_sum_bound
    (hd : 2≤d) (k : ℕ) (hk : 0<k) {r R L Q : ℝ}
    (hr : 0<r) (hR : 0<R) (hL : 0<L) (hQ : 1≤Q)
    :
    ∃ C N : ℝ, 1 ≤ C ∧ 1 ≤ N ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ (Ω : TopologicalSpace.Opens (E d))
      (M : FixedRealization Ω) (K U : Set (E d)), U⊆(Ω : Set (E d)) →
      (∀ t,((M.mesh.T t).cell∩K).Nonempty → star M.mesh t⊆U) →
      (∀ i,r≤physicalInradius (M.mesh.T i).refCell ∧ diam (M.mesh.T i).refCell≤R) →
      (∀ t,((M.mesh.T t).cell∩K).Nonempty → ∀ i,VertexNeighbors M.mesh t i →
        diam (M.mesh.T t).cell/Q≤diam (M.mesh.T i).cell ∧
        diam (M.mesh.T i).cell≤Q*diam (M.mesh.T t).cell) →
      (∀ t,((M.mesh.T t).cell∩K).Nonempty → ∀ i,VertexNeighbors M.mesh t i →
        ∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
          diam (M.mesh.T i).cell*‖fderiv ℝ (M.mesh.T i).inverse x‖≤L) →
      ∀ φ : Fin d → TestFunction Ω ℝ ⊤,
      (∀ a,EqOn (φ a : E d → ℝ) (fun x => x a) U) →
      ∀ u : Fin d → (M.mesh.pkStage k).V,
      FullMappedNodal.coordinateCost M.mesh k K≤
        ENNReal.ofReal ((d:ℝ)^2*(C*τ^4))*volume U+
          ENNReal.ofReal ((d:ℝ)*(C/(τ^d)^2*N))*
            ∑ a : Fin d,ENNReal.ofReal (‖H01_gradient Ω (H01_test Ω (φ a)-(show H01 Ω from (u a).val))‖^2) := by
  obtain ⟨C,hC,hcell⟩ := exists_scalar_defect_bound hd k hk hr hR hL hQ
  obtain ⟨c,hc,hvolume⟩ := exists_uniform_physical_volume_lower (by omega : 0<d) hr hR hL
  let N := neighborPackingConstant d c Q
  have hN : 1 ≤ N := neighborPackingConstant_ge_one hc hQ
  refine ⟨C,N,hC,hN,?_⟩
  intro τ hτ hτ1 Ω M K U hUΩ hbuffer href hsize hInv φ hφ u
  let ε := C*τ^4
  let D := C/(τ^d)^2
  let A := D*N
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hD : 0 ≤ D := by unfold D; positivity
  choose Cg g p hg hv hgradient hmatch hp using
    fun a : Fin d => exists_fullPk_continuous_representative M k (u a)
  let s := meetingCells M.mesh K
  let G : Fin d → E d → ℝ≥0∞ := fun a => H01GradientErrorDensity (φ a) (show H01 Ω from (u a).val)
  have hsub : ∀ t∈s,(M.mesh.T t).cell⊆U := by
    intro t ht
    exact (central_subset_star M.mesh t).trans (hbuffer t ((mem_meetingCells M.mesh K t).mp ht))
  have hlocal (t : Fin M.mesh.n) (ht : t∈s) (a : Fin d) :
      gradientCost (M.mesh.T t).cell (scalarCoordinateResidual M.mesh k t a)≤
        ENNReal.ofReal ε*volume (M.mesh.T t).cell+
          ENNReal.ofReal D*(∫⁻ x in star M.mesh t,G a x) := by
    have hm := (mem_meetingCells M.mesh K t).mp ht
    have hstar := hbuffer t hm
    have he := hcell τ hτ hτ1 Ω M t (hstar.trans hUΩ) (fun i _ => href i)
      (fun i hi => (hsize t hm i hi).1) (hInv t hm) (u a) (Cg a) (g a) (p a)
      (hg a) (hv a) (hmatch a) (hp a) a
    rw [star_residual_cost_eq_H01_error M t a (φ a) (u a) (g a) (p a)
      (hmatch a) (hp a) (fun x hx => hφ a (hstar hx))] at he
    exact he
  have hselectedSize : ∀ t∈s,∀ i,VertexNeighbors M.mesh t i →
      diam (M.mesh.T t).cell/Q≤diam (M.mesh.T i).cell ∧
      diam (M.mesh.T i).cell≤Q*diam (M.mesh.T t).cell :=
    fun t ht => hsize t ((mem_meetingCells M.mesh K t).mp ht)
  have hselectedVol : ∀ t∈s,c*(diam (M.mesh.T t).cell)^d≤(volume (M.mesh.T t).cell).toReal := by
    intro t ht
    have hself : VertexNeighbors M.mesh t t :=
      ⟨⟨0,Nat.zero_lt_succ d⟩,⟨0,Nat.zero_lt_succ d⟩,rfl⟩
    exact hvolume Ω M t (href t).1 (href t).2
      (hInv t ((mem_meetingCells M.mesh K t).mp ht) t hself)
  have hgrad (a : Fin d) : (∑ t∈s,∫⁻ x in star M.mesh t,G a x)≤
      ENNReal.ofReal N*ENNReal.ofReal (‖H01_gradient Ω (H01_test Ω (φ a)-(show H01 Ω from (u a).val))‖^2) :=
    (selected_star_integrals_le (by omega) M.mesh s hc hQ hselectedSize hselectedVol (G a)).trans
      (mul_le_mul_right (L2_representative_square (H01_gradient Ω
        (H01_test Ω (φ a)-(show H01 Ω from (u a).val)))).ge _)
  have hfull (t : Fin M.mesh.n) (ht : t∈s) :
      (∫⁻ x in (M.mesh.T t).cell,
        ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M.mesh k t) x-
          ContinuousLinearMap.id ℝ (E d)‖^2))≤
        ((d:ℝ≥0∞)^2*ENNReal.ofReal ε)*volume (M.mesh.T t).cell+
          ((d:ℝ≥0∞)*ENNReal.ofReal D)*∑ a : Fin d,∫⁻ x in star M.mesh t,G a x := by
    calc
      _≤(d:ℝ≥0∞)*∑ a : Fin d,gradientCost (M.mesh.T t).cell
          (scalarCoordinateResidual M.mesh k t a) := coordinate_defect_cost_le_rows M k t
      _≤(d:ℝ≥0∞)*∑ a : Fin d,
          (ENNReal.ofReal ε*volume (M.mesh.T t).cell+
            ENNReal.ofReal D*(∫⁻ x in star M.mesh t,G a x)) :=
        mul_le_mul_right (Finset.sum_le_sum (fun a _ => hlocal t ht a)) _
      _=_ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,← Finset.mul_sum,mul_add]
        simp only [pow_two,mul_assoc]
  change FullMappedNodal.coordinateCost M.mesh k K ≤
    ENNReal.ofReal ((d:ℝ)^2*ε)*volume U +
      ENNReal.ofReal ((d:ℝ)*A)*
        ∑ a : Fin d, ENNReal.ofReal (‖H01_gradient Ω
          (H01_test Ω (φ a)-(show H01 Ω from (u a).val))‖^2)
  calc
    _≤∑ t∈s,∫⁻ x in (M.mesh.T t).cell,
        ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M.mesh k t) x-
          ContinuousLinearMap.id ℝ (E d)‖^2) := coordinateCost_le_meeting_cells M.mesh k K
    _≤∑ t∈s,(((d:ℝ≥0∞)^2*ENNReal.ofReal ε)*volume (M.mesh.T t).cell+
        ((d:ℝ≥0∞)*ENNReal.ofReal D)*∑ a : Fin d,∫⁻ x in star M.mesh t,G a x) :=
      Finset.sum_le_sum hfull
    _=((d:ℝ≥0∞)^2*ENNReal.ofReal ε)*(∑ t∈s,volume (M.mesh.T t).cell)+
        ((d:ℝ≥0∞)*ENNReal.ofReal D)*∑ a : Fin d,∑ t∈s,∫⁻ x in star M.mesh t,G a x := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
    _≤((d:ℝ≥0∞)^2*ENNReal.ofReal ε)*volume U+
        ((d:ℝ≥0∞)*ENNReal.ofReal D)*∑ a : Fin d,
          ENNReal.ofReal N*ENNReal.ofReal (‖H01_gradient Ω (H01_test Ω (φ a)-(show H01 Ω from (u a).val))‖^2) :=
      add_le_add (mul_le_mul_right (selected_cell_volumes_le M.mesh s hsub) _)
        (mul_le_mul_right (Finset.sum_le_sum (fun a _ => hgrad a)) _)
    _=_ := by
      rw [← Finset.mul_sum,ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (Nat.cast_nonneg _) 2,ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      rw [show ENNReal.ofReal A=ENNReal.ofReal D*ENNReal.ofReal N from
        ENNReal.ofReal_mul hD]
      simp only [mul_assoc]

end RitzPk.LocalDefect
