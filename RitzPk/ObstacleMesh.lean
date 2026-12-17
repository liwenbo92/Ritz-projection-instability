import RitzPk.ObstacleCell
import RitzPk.Completion.Core.AffineInsertionSubmesh

/-! Physical mesh facts and exact assembly on the entire fitted domain. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Inverse
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {d k : ℕ}
open scoped Distributions ENNReal
variable {D : TopologicalSpace.Opens (E d)} {κ : ℝ}

theorem inner_ball (hd : 0 < d) (M : BoundaryFittedMesh D) (hne : (D : Set (E d)).Nonempty)
    (hk : 0 < κ) (hs : M.ShapeBound κ) (hμ : 0 < M.minDiameter)
    (s : simplicialTopCells M.complex) :
    ∃ z : E d, closedBall z (diam (simplicialTopCellHull M.complex s)*(1/(2*κ))) ⊆
      simplicialTopCellHull M.complex s := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let K := simplicialTopCellHull M.complex s
  have hne' : K.Nonempty := convexHull_nonempty_iff.mpr
    (M.complex.nonempty_of_mem_faces s.property.1)
  have hh : M.minDiameter ≤ diam K := (M.minDiameter_isLeast hne).2 (mem_range_self s)
  have hl : diam K*(1/(2*κ)) < physicalInradius K := by
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    have hi : diam K ≤ κ*physicalInradius K := (div_le_iff₀ (hs s).1).mp (hs s).2
    linarith
  obtain ⟨r,⟨_,z,hz⟩,hr⟩ := (lt_csSup_iff
    (inscribedRadii_bddAbove (simplicialTopCellHull_isCompact M.complex s).isBounded)
    (inscribedRadii_nonempty hne')).mp hl
  exact ⟨z,(closedBall_subset_closedBall hr.le).trans hz⟩

theorem sum_volume (M : BoundaryFittedMesh D) [Fintype (simplicialTopCells M.complex)]
    {B : Set (E d)} (hb : IsCompact B) (hD : (D : Set (E d)) ⊆ B) :
    (∑ s, volume.real (simplicialTopCellHull M.complex s)) ≤ volume.real B := by
  let S := ⋃ s, simplicialTopCellHull M.complex s
  have hs : S ⊆ B := by
    refine iUnion_subset fun s => ?_
    apply subset_trans _ (closure_minimal hD hb.isClosed)
    rw [←M.carrier_eq]
    exact _root_.Geometry.SimplicialComplex.convexHull_subset_space s.property.1
  have hsc : IsCompact S := isCompact_iUnion (simplicialTopCellHull_isCompact M.complex)
  let f := S.indicator (fun _ => (1:ℝ))
  have hi : Integrable f volume := (integrable_indicator_iff hsc.measurableSet).mpr
    (continuousOn_const.integrableOn_compact hsc)
  have val (K : Set (E d)) (hK : MeasurableSet K) (h : K ⊆ S) :
      (∫ x in K, f x) = volume.real K := by
    rw [setIntegral_congr_fun hK (show EqOn f (fun _ => 1) K from
      fun _ hx => indicator_of_mem (h hx) _),setIntegral_const,smul_eq_mul,mul_one]
  have ht := integral_physicalTopCellUnion M.complex id Function.injective_id hi
  change (∫ x in S, f x) = ∑ s, ∫ x in simplicialTopCellHull M.complex s, f x at ht
  rw [val S hsc.measurableSet (Subset.refl _)] at ht
  apply le_trans _ (measureReal_mono hs hb.measure_lt_top.ne)
  rw [ht]
  exact le_of_eq (Finset.sum_congr rfl (fun s _ =>
    (val _ (simplicialTopCellHull_measurableSet M.complex s)
      (subset_iUnion (simplicialTopCellHull M.complex) s)).symm))

theorem mesh_sum (M : BoundaryFittedMesh D) [Fintype (simplicialTopCells M.complex)]
    (u v : H01 D) :
    H01_dirichlet D u v = ∑ s, ∫ x in simplicialTopCellHull M.complex s,
      inner ℝ (H01_gradient D u x) (H01_gradient D v x) := by
  refine H01_dirichlet_eq_sum_on_supported_topCells D M.complex id Function.injective_id u v ?_
  have hclosed := (isCompact_iUnion (simplicialTopCellHull_isCompact M.complex)).isClosed
  filter_upwards [ae_restrict_of_ae (H01_zero_outside D u.property).1,
    ae_restrict_mem hclosed.measurableSet.compl] with x hx hxout
  exact hx (fun hxD => hxout
    (simplicialTopCellHull_cover D M.complex M.finite_faces M.carrier_eq hxD))

end RitzPk.Obstacle.Inverse
