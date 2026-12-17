import RitzPk.Completion.Public.RegularMovingCharts

/-!
# Shape and size of a reconstructed sibling before filling

All constants come from the initial reservoir and the fixed chart
bound. There is no dependence on any shape estimate for newly created
cells. This order prevents a circular choice of the refinement budget.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.SmoothCut
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open Geometry Geometry.PersistentFixed Geometry.PersistentReference
open scoped Classical NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}

theorem sibling_measurements (hd : 0 < d) (I : Grid.InitialReservoir R) :
    ∃ l u κ : ℝ, 0 < l ∧ 0 < u ∧ 0 < κ ∧
    ∀ p (X : ReservoirState I p) g (hg : 0 < g)
      (V : FixedRealization Ω) (i : Fin V.mesh.n),
      (V.mesh.T i).refCell = ((X.fine g).mesh.T (X.host g hg)).refCell →
      (∀ t, ClosedCellBiLipschitz (V.mesh.T t) (bound R)) →
      (0 < physicalInradius (V.mesh.T i).cell ∧
        diam (V.mesh.T i).cell / physicalInradius (V.mesh.T i).cell ≤ κ) ∧
      dyadic (p+g) * l ≤ diam (V.mesh.T i).cell ∧
      diam (V.mesh.T i).cell ≤ dyadic (p+g) * u := by
  letI : NeZero d := ⟨hd.ne'⟩
  let D := diam (affineBasisHull I.basis)
  let r := physicalInradius (affineBasisHull I.basis)
  let L := bound R
  have hL := bound_pos R
  have hb := (affineBasisHull_isCompact I.basis).isBounded
  have hn := affineBasisHull_interior_nonempty I.basis
  have hr : 0 < r := physicalInradius_pos_of_nonempty_interior hb hn
  let C := D/r+1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (div_nonneg diam_nonneg hr.le) zero_lt_one
  have hs : D/r ≤ C := le_add_of_nonneg_right zero_le_one
  have hD : 0 < D := (AffineSimplexNormalization.physical_ball_of_shape hd I.basis hC hr hs).1
  refine ⟨D/L,L*D,2*L^2*C,div_pos hD hL,mul_pos hL hD,
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hL)) hC,?_⟩
  intro p X g hg V i he hm
  let W : FixedRealization Ω := { V with chartBound := fun _ => L, chartBiLipschitz := hm }
  have hsize := FixedChart.image_diameter_bounds (V.mesh.T i) (hm i)
    (Set.Subset.refl _) (Host.chart_ref_compact _)
  rw [Host.chart_forward_image,he,host_referenceDiameter X g hg] at hsize
  have hshape : 0 < physicalInradius (V.mesh.T i).refCell ∧
      diam (V.mesh.T i).refCell / physicalInradius (V.mesh.T i).refCell ≤ C := by
    have hsim : (siblingSimilarity I (p+g) : E d → E d) =
        fun x => siblingCenter I (p+g)+dyadic (p+g) • x :=
      funext fun x => cutPhysicalSimilarity_apply _ _ _ x
    rw [he,← siblingSimilarity_image X g hg,hsim]
    have ht := physical_shape_ratio_similarity (hn.mono interior_subset)
      hb hr (siblingCenter I (p+g)) _ (dyadic_pos (p+g))
    exact ⟨ht.1,ht.2.trans_le hs⟩
  have hne : (V.mesh.T i).refCell.Nonempty := by
    obtain ⟨x,hx⟩ := V.mesh.interiorsNonempty i
    exact ⟨_,(V.mesh.T i).mapsInverse (interior_subset hx)⟩
  have hphysical := FixedChart.image_shape_bound hd W i (Set.Subset.refl _)
    (Host.chart_ref_compact _) hne hshape.1 hshape.2
  rw [Host.chart_forward_image] at hphysical
  refine ⟨hphysical,?_,?_⟩
  · rw [← mul_div_assoc]
    exact hsize.1
  · rw [mul_left_comm]
    exact hsize.2

end RitzPk.Completion.Public.RegularPhysical.Moving
