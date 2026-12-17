import RitzPk.Completion.Geometry.NormalizedReferenceGeometry
import RitzPk.Completion.Geometry.FixedGridBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedGrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzMain.Geometry.OrderedRefinement
open FixedChart NormalizedReference AffineSimplexNormalization
open scoped Classical

variable {d : ℕ}

theorem basisEquiv_macroLinear (q b : AffineBasis (Fin (d+1)) ℝ (E d))
    (z : Fin d → ℝ) :
    (basisEquiv q b).linear (macroLinearEquiv q z) = macroLinearEquiv b z := by
  change (macroReferenceEquiv b).linear
    ((macroReferenceEquiv q).linear.symm ((macroReferenceEquiv q).linear z)) =
      (macroReferenceEquiv b).linear z
  rw [LinearEquiv.symm_apply_apply]

/-- Uniform linear bounds for every actual ordered original reference
basis, derived before the original domain, mesh and cell index. -/
theorem exists_uniform_ordered_reference_linear_bounds (hd : 0 < d)
    (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (M : MappedMesh D),
        M.MetricBounds L → M.ShapeBound κ →
        ∀ i (z : Fin d → ℝ),
          m * ‖z‖ ≤ ‖macroLinearEquiv (orderedReferenceBasis M i) z‖ ∧
          ‖macroLinearEquiv (orderedReferenceBasis M i) z‖ ≤ C * ‖z‖ := by
  let q := AffineSimplexNormalization.referenceBasis d
  obtain ⟨v,hv,hvolume⟩ := exists_reference_measure_lower hd L κ hL hκ
  obtain ⟨m,C,hm,hC,hbasis⟩ :=
    exists_basisEquiv_bounds_of_diameter_measure q L v hL hv
  obtain ⟨mq,Cq,hmq,hCq,hq⟩ :=
    exists_macroLinearEquiv_uniform_bounds (fun _ : Unit => q)
  refine ⟨m*mq,C*Cq,mul_pos hm hmq,mul_pos hC hCq,?_⟩
  intro D M hmetric hshape i z
  let b := orderedReferenceBasis M i
  have hdia : diam (affineBasisHull b) ≤ L := by
    rw [orderedReferenceBasis_hull]
    exact reference_diameter_le_of_normalized_lower M i hL
      (cell_diameter_pos hd M i) (fun x hx y hy => (hmetric.2 i x hx y hy).1)
  have hvol : v ≤ (referenceMeasure d).real (affineBasisHull b) := by
    rw [orderedReferenceBasis_hull]
    exact hvolume (M.T i) (cell_diameter_pos hd M i)
      (fun x hx y hy => (hmetric.2 i x hx y hy).2) (hshape i).1 (hshape i).2
  have h := hbasis b hdia hvol (macroLinearEquiv q z) 0
  have he : basisEquiv q b (macroLinearEquiv q z) - basisEquiv q b 0 =
      macroLinearEquiv b z := by
    calc
      _ = (basisEquiv q b).linear (macroLinearEquiv q z) := by
        simpa only [vsub_eq_sub,sub_zero] using!
          ((basisEquiv q b).toAffineMap.linearMap_vsub (macroLinearEquiv q z) 0).symm
      _ = _ := basisEquiv_macroLinear q b z
  simp only [dist_eq_norm,sub_zero,he] at h
  constructor
  · calc
      (m*mq)*‖z‖ = m*(mq*‖z‖) := by ring
      _ ≤ m*‖macroLinearEquiv q z‖ :=
        mul_le_mul_of_nonneg_left (hq () z).1 hm.le
      _ ≤ ‖macroLinearEquiv b z‖ := h.1
  · calc
      ‖macroLinearEquiv b z‖ ≤ C*‖macroLinearEquiv q z‖ := h.2
      _ ≤ C*(Cq*‖z‖) := mul_le_mul_of_nonneg_left (hq () z).2 hC.le
      _ = (C*Cq)*‖z‖ := by ring

/-- The actual reference carriers have common size and shape constants
before every normalized input mesh and every positive integer resolution. -/
theorem exists_uniform_reference_bounds (hd : 0 < d)
    (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ a b κr : ℝ, 0 < a ∧ 0 < b ∧ 0 < κr ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (M : MappedMesh D),
        M.MetricBounds L → M.ShapeBound κ →
        ∀ (N : ℕ) (hN : 0 < N) (s : Index M N hN),
          (carrier M N hN s).Nonempty ∧
          a * (N : ℝ)⁻¹ ≤ diam (carrier M N hN s) ∧
          diam (carrier M N hN s) ≤ b * (N : ℝ)⁻¹ ∧
          0 < physicalInradius (carrier M N hN s) ∧
          diam (carrier M N hN s) / physicalInradius (carrier M N hN s) ≤ κr := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨m,C,hm,hC,hlinear⟩ := exists_uniform_ordered_reference_linear_bounds hd L κ hL hκ
  obtain ⟨a,b,κr,ha,hb,hκr,hgrid⟩ := exists_grid_physical_shape_bounds d (F := E d) hm hC
  refine ⟨a,b,κr,ha,hb,hκr,?_⟩
  intro D M hmetric hshape N hN s
  obtain ⟨q,hq⟩ := carrier_eq_grid_hull M N hN s
  rw [hq]
  have h := hgrid N hN q.val.1 q.val.2
    (macroLinearEquiv (orderedReferenceBasis M s.1)) (orderedReferenceBasis M s.1 0)
    (fun z => (hlinear D M hmetric hshape s.1 z).1)
    (fun z => (hlinear D M hmetric hshape s.1 z).2)
  have h' : let P := affineBasisHull (bases M s.1 N hN q)
      P.Nonempty ∧ Bornology.IsBounded P ∧ a * (N : ℝ)⁻¹ ≤ diam P ∧
        diam P ≤ b * (N : ℝ)⁻¹ ∧ 0 < physicalInradius P ∧
        diam P / physicalInradius P ≤ κr := by
    simpa only [bases,macroGridBases,affineBasisHull,
      ← macroGridCellBasis_eq_affineImageBasis] using h
  exact ⟨h'.1,h'.2.2.1,h'.2.2.2.1,h'.2.2.2.2.1,h'.2.2.2.2.2⟩

end RitzPk.Completion.Geometry.FixedGrid
