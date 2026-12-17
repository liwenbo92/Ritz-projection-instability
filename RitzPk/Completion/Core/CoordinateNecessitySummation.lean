import RitzPk.Completion.Core.CoordinateNecessityH01
import RitzPk.Completion.Core.CompleteNodalError

/-!
# Actual finite-cell sum for two-sided coordinate necessity

Only cells meeting K are selected.  Their WHOLE physical carriers lie
in one previously fixed compact buffer, where the smooth coordinate
tests agree exactly with the original coordinates.  The original
AE-disjointness bounds both volume and each actual H01 gradient-error
integral once.  Neither the number of selected cells nor a minimum
diameter appears in the estimate.  ENNReal costs remain literal.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CoordinateNecessity
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical BigOperators ENNReal NNReal Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def meetingCells (M : MappedMesh Ω) (K : Set (E d)) : Finset (Fin M.n) :=
  Finset.univ.filter (fun i => ((M.T i).cell∩K).Nonempty)

@[simp] theorem mem_meetingCells (M : MappedMesh Ω) (K : Set (E d)) (i : Fin M.n) :
    i∈meetingCells M K ↔ ((M.T i).cell∩K).Nonempty := by
  simp only [meetingCells,Finset.mem_filter,Finset.mem_univ,true_and]

theorem selected_cell_integrals_le (M : MappedMesh Ω) (s : Finset (Fin M.n))
    (g : E d → ℝ≥0∞) {U : Set (E d)}
    (hsub : ∀ i∈s, (M.T i).cell ⊆ U) :
    (∑ i∈s, ∫⁻ x in (M.T i).cell, g x) ≤ ∫⁻ x in U, g x := by
  have hd : (s : Set (Fin M.n)).Pairwise
      (fun i j => AEDisjoint volume (M.T i).cell (M.T j).cell) :=
    fun i _ j _ hij => M.aeDisjoint hij
  rw [← lintegral_biUnion_finset₀ hd
    (fun i _ => (M.T i).compactCell.measurableSet.nullMeasurableSet)]
  apply lintegral_mono_set
  exact iUnion₂_subset hsub

theorem selected_cell_volumes_le (M : MappedMesh Ω) (s : Finset (Fin M.n))
    {U : Set (E d)} (hsub : ∀ i∈s, (M.T i).cell ⊆ U) :
    (∑ i∈s, volume (M.T i).cell) ≤ volume U := by
  simpa only [lintegral_const,Measure.restrict_apply_univ,one_mul] using
    selected_cell_integrals_le M s (fun _ => (1 : ℝ≥0∞)) hsub

theorem coordinateCost_le_meeting_cells (M : MappedMesh Ω) (k : ℕ) (K : Set (E d)) :
    FullMappedNodal.coordinateCost M k K ≤
      ∑ i∈meetingCells M K, ∫⁻ x in (M.T i).cell,
        ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M k i) x-
          ContinuousLinearMap.id ℝ (E d)‖^2) := by
  unfold FullMappedNodal.coordinateCost CellIntegral.cost
  have he : (∑ i : Fin M.n, ∫⁻ x in K∩(M.T i).cell,
      ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M k i) x-
        ContinuousLinearMap.id ℝ (E d)‖^2)) =
      ∑ i∈meetingCells M K, ∫⁻ x in K∩(M.T i).cell,
        ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M k i) x-
          ContinuousLinearMap.id ℝ (E d)‖^2) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    have hm : ¬ ((M.T i).cell∩K).Nonempty := fun h => hnot ((mem_meetingCells M K i).mpr h)
    have hz : K∩(M.T i).cell=∅ := by
      rw [inter_comm]
      exact not_nonempty_iff_eq_empty.mp hm
    rw [hz,setLIntegral_empty]
  rw [he]
  apply Finset.sum_le_sum
  intro i hi
  exact lintegral_mono_set inter_subset_right

/-- Constants precede the mesh and all H01 competitors.  The only
test condition is exact coordinate agreement on one full buffer.
Every local estimate and every weak-gradient identity is derived. -/
theorem exists_local_coordinateCost_control
    (hd : 0 < d) (k : ℕ) (hk : 0 < k)
    {r R L : ℝ} (hr : 0 < r) (hR : 0 < R) (hL : 0 < L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Ω : TopologicalSpace.Opens (E d))
      (M : FixedRealization Ω) (K U : Set (E d)),
      (∀ i, ((M.mesh.T i).cell∩K).Nonempty → (M.mesh.T i).cell⊆U) →
      (∀ i, r≤physicalInradius (M.mesh.T i).refCell ∧ diam (M.mesh.T i).refCell≤R) →
      (∀ i, ((M.mesh.T i).cell∩K).Nonempty →
        ∀ x∈(M.mesh.T i).refCell, ∀ y∈(M.mesh.T i).refCell,
          (diam (M.mesh.T i).cell/L)*dist x y≤
            dist ((M.mesh.T i).forward x) ((M.mesh.T i).forward y) ∧
          dist ((M.mesh.T i).forward x) ((M.mesh.T i).forward y)≤
            L*diam (M.mesh.T i).cell*dist x y) →
      ∀ φ : Fin d → TestFunction Ω ℝ ⊤,
      (∀ t, EqOn (φ t : E d → ℝ) (fun x => x t) U) →
      ∀ u : Fin d → (M.mesh.pkStage k).V,
        FullMappedNodal.coordinateCost M.mesh k K ≤
          ENNReal.ofReal ((d : ℝ)^2*ε)*volume U+
            ENNReal.ofReal ((d : ℝ)*A)*
              ∑ t : Fin d, ENNReal.ofReal (‖H01_test Ω (φ t)-(show H01 Ω from (u t).val)‖^2) := by
  obtain ⟨A,hA,hcell⟩ := exists_uniform_scalar_coordinate_cell_control hd k hk hr hR hL ε hε
  refine ⟨A,hA,?_⟩
  intro Ω M K U hbuffer href hmetric φ hφ u
  let s := meetingCells M.mesh K
  let G : Fin d → E d → ℝ≥0∞ := fun t => H01GradientErrorDensity (φ t) (show H01 Ω from (u t).val)
  have hsub : ∀ i∈s, (M.mesh.T i).cell⊆U :=
    fun i hi => hbuffer i ((mem_meetingCells M.mesh K i).mp hi)
  have hscalar (i : Fin M.mesh.n) (hi : i∈s) (t : Fin d) :
      gradientCost (M.mesh.T i).cell (scalarCoordinateResidual M.mesh k i t) ≤
        ENNReal.ofReal ε*volume (M.mesh.T i).cell+
          ENNReal.ofReal A*(∫⁻ x in (M.mesh.T i).cell, G t x) := by
    obtain ⟨p,hpval,hpgrad⟩ := exists_trial_polynomial_value_gradient M k (u t) i
    have hm := (mem_meetingCells M.mesh K i).mp hi
    have h := hcell Ω M i (href i).1 (href i).2 (hmetric i hm) t p
    have he := polynomialCoordinateResidual_density_eq M k i t (φ t) (u t) p hpgrad
      (fun x hx => hφ t (hsub i hi hx))
    have hcost : gradientCost (M.mesh.T i).cell
        (polynomialCoordinateResidual (M.mesh.T i) t p)=∫⁻ x in (M.mesh.T i).cell,G t x :=
      lintegral_congr_ae he
    rwa [hcost] at h
  have hlocal (i : Fin M.mesh.n) (hi : i∈s) :
      (∫⁻ x in (M.mesh.T i).cell,
        ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M.mesh k i) x-
          ContinuousLinearMap.id ℝ (E d)‖^2)) ≤
        ((d : ℝ≥0∞)^2*ENNReal.ofReal ε)*volume (M.mesh.T i).cell+
          ((d : ℝ≥0∞)*ENNReal.ofReal A)*
            ∑ t : Fin d, ∫⁻ x in (M.mesh.T i).cell, G t x := by
    calc
      _ ≤ (d : ℝ≥0∞)*∑ t : Fin d,
          gradientCost (M.mesh.T i).cell (scalarCoordinateResidual M.mesh k i t) :=
        coordinate_defect_cost_le_rows M k i
      _ ≤ (d : ℝ≥0∞)*∑ t : Fin d,
          (ENNReal.ofReal ε*volume (M.mesh.T i).cell+
            ENNReal.ofReal A*(∫⁻ x in (M.mesh.T i).cell, G t x)) :=
        mul_le_mul_left' (Finset.sum_le_sum (fun t _ => hscalar i hi t)) _
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,← Finset.mul_sum,mul_add]
        simp only [pow_two,mul_assoc]
  have hvolume := selected_cell_volumes_le M.mesh s hsub
  have hgrad (t : Fin d) : (∑ i∈s,∫⁻ x in (M.mesh.T i).cell,G t x) ≤
      ENNReal.ofReal (‖H01_test Ω (φ t)-(show H01 Ω from (u t).val)‖^2) := by
    have h := selected_cell_integrals_le M.mesh s (G t)
      (show ∀ i∈s, (M.mesh.T i).cell⊆univ from fun _ _ => subset_univ _)
    rw [setLIntegral_univ] at h
    exact h.trans (H01GradientErrorIntegral_le_norm (φ t) (show H01 Ω from (u t).val))
  calc
    _ ≤ ∑ i∈s, ∫⁻ x in (M.mesh.T i).cell,
        ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M.mesh k i) x-
          ContinuousLinearMap.id ℝ (E d)‖^2) := coordinateCost_le_meeting_cells M.mesh k K
    _ ≤ ∑ i∈s,
        (((d : ℝ≥0∞)^2*ENNReal.ofReal ε)*volume (M.mesh.T i).cell+
          ((d : ℝ≥0∞)*ENNReal.ofReal A)*
            ∑ t : Fin d, ∫⁻ x in (M.mesh.T i).cell, G t x) :=
      Finset.sum_le_sum hlocal
    _ = ((d : ℝ≥0∞)^2*ENNReal.ofReal ε)*(∑ i∈s,volume (M.mesh.T i).cell)+
        ((d : ℝ≥0∞)*ENNReal.ofReal A)*
          ∑ t : Fin d, ∑ i∈s,∫⁻ x in (M.mesh.T i).cell,G t x := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
    _ ≤ ((d : ℝ≥0∞)^2*ENNReal.ofReal ε)*volume U+
        ((d : ℝ≥0∞)*ENNReal.ofReal A)*
          ∑ t : Fin d, ENNReal.ofReal (‖H01_test Ω (φ t)-(show H01 Ω from (u t).val)‖^2) :=
      add_le_add (mul_le_mul_left' hvolume _)
        (mul_le_mul_left' (Finset.sum_le_sum (fun t _ => hgrad t)) _)
    _ = _ := by
      rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (Nat.cast_nonneg _) 2,
        ENNReal.ofReal_natCast,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

end RitzPk.Completion.CoordinateNecessity
