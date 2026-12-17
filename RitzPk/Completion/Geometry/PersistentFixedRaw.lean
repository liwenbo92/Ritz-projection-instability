import RitzPk.Completion.Geometry.FixedGridDifferentiation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric MeasureTheory Filter
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

structure RawSubdivision (R : FixedRealization D) where
  mesh : MappedMesh D
  parent : Fin mesh.n → Fin R.mesh.n
  referenceInto : ∀ a, (mesh.T a).refCell ⊆ (R.mesh.T (parent a)).refCell
  forward_eq : ∀ a, (mesh.T a).forward = (R.mesh.T (parent a)).forward
  inverse_eq : ∀ a, (mesh.T a).inverse = (R.mesh.T (parent a)).inverse
  faceToFace : mesh.FaceToFace
  compatible : mesh.CompatibleMaps
  boundaryFitted : mesh.BoundaryFitted

namespace RawSubdivision
variable {R : FixedRealization D} (S : RawSubdivision R)

/-- Each stage is a genuine realization; its chart constant comes from
the original parent, with no inductive product of distortion constants. -/
def realization : FixedRealization D where
  mesh := S.mesh
  faceToFace := S.faceToFace
  compatible := S.compatible
  boundaryFitted := S.boundaryFitted
  chartBound a := R.chartBound (S.parent a)
  chartBiLipschitz a := by
    refine ⟨(R.chartBiLipschitz (S.parent a)).1, ?_⟩
    intro x hx y hy
    rw [S.forward_eq a]
    exact (R.chartBiLipschitz (S.parent a)).2 x (S.referenceInto a hx)
      y (S.referenceInto a hy)

def fixedRefinement : FixedRefinement R S.mesh where
  parent := S.parent
  reference _ := AffineMap.id ℝ (E d)
  referenceInto := S.referenceInto
  forwardIdentity a x _ := by
    simpa only [Function.comp_apply, AffineMap.id_apply] using! congrFun (S.forward_eq a) x
  faceToFace := S.faceToFace
  compatible := S.compatible
  boundaryFitted := S.boundaryFitted

def refl (R : FixedRealization D) : RawSubdivision R where
  mesh := R.mesh
  parent := id
  referenceInto _ := Subset.rfl
  forward_eq _ := rfl
  inverse_eq _ := rfl
  faceToFace := R.faceToFace
  compatible := R.compatible
  boundaryFitted := R.boundaryFitted

/-- The composed geometry still uses the first original chart literally.
The intermediate physical mesh and actual parent labels are retained. -/
def trans (T : RawSubdivision S.realization) : RawSubdivision R where
  mesh := T.mesh
  parent a := S.parent (T.parent a)
  referenceInto a := (T.referenceInto a).trans (S.referenceInto (T.parent a))
  forward_eq a := (T.forward_eq a).trans (S.forward_eq (T.parent a))
  inverse_eq a := (T.inverse_eq a).trans (S.inverse_eq (T.parent a))
  faceToFace := T.faceToFace
  compatible := T.compatible
  boundaryFitted := T.boundaryFitted

theorem physical_subset (a : Fin S.mesh.n) :
    (S.mesh.T a).cell ⊆ (R.mesh.T (S.parent a)).cell := by
  intro x hx
  have h := (R.mesh.T (S.parent a)).mapsForward
    (S.referenceInto a ((S.mesh.T a).mapsInverse hx))
  rw [← S.forward_eq a, (S.mesh.T a).rightInverse hx] at h
  exact h

theorem original_image (a : Fin S.mesh.n) :
    (R.mesh.T (S.parent a)).forward '' (S.mesh.T a).refCell = (S.mesh.T a).cell := by
  rw [← S.forward_eq a]
  exact FixedChart.forward_image S.mesh a

/-- The reference size is controlled by the physical size in the one
fixed original chart. No normalizing map of a later child enters this cap. -/
theorem reference_diameter_le (a : Fin S.mesh.n) :
    diam (S.mesh.T a).refCell ≤
      FixedChart.commonChartBound R * S.mesh.maxDiameter := by
  have h := (FixedChart.image_diameter_bounds (R.mesh.T (S.parent a))
    (R.chartBiLipschitz (S.parent a)) (S.referenceInto a)
    (Host.chart_ref_compact (S.mesh.T a))).1
  rw [S.original_image a] at h
  have hsize := (div_le_iff₀ (R.chartBiLipschitz (S.parent a)).1).mp h
  calc
    _ ≤ diam (S.mesh.T a).cell * R.chartBound (S.parent a) := hsize
    _ ≤ S.mesh.maxDiameter * FixedChart.commonChartBound R :=
      mul_le_mul (FixedChart.cell_diameter_bounds S.mesh a).2
        (FixedChart.chartBound_le_common R (S.parent a))
        (R.chartBiLipschitz (S.parent a)).1.le
        ((diam_nonneg : 0 ≤ diam (S.mesh.T a).cell).trans
          (FixedChart.cell_diameter_bounds S.mesh a).2)
    _ = _ := mul_comm _ _

end RawSubdivision

/-- Original AE-disjointness selects a unique old parent almost
everywhere. It is not a pointwise claim at shared whole faces. -/
theorem ae_unique_original_cell (R : FixedRealization D) :
    ∀ᵐ x ∂volume, ∀ i j : Fin R.mesh.n,
      x ∈ (R.mesh.T i).cell → x ∈ (R.mesh.T j).cell → i = j := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall (fun _ _ _ => hij)
  · have hnot : ∀ᵐ x ∂volume, x ∉ (R.mesh.T i).cell ∩ (R.mesh.T j).cell := by
      apply ae_iff.mpr
      simpa only [not_not, Set.setOf_mem_eq] using! R.mesh.aeDisjoint hij
    filter_upwards [hnot] with x hx hi hj
    exact False.elim (hx ⟨hi, hj⟩)

/-- The physical cover and exact original parent maps give a containing
child of the correct parent at every stage, at almost every old-cell point.
No separately assumed parent-cover or canonical-grid inclusion is needed. -/
theorem ae_containing_child (R : FixedRealization D)
    (S : ℕ → RawSubdivision R) (i : Fin R.mesh.n) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell, ∀ j : ℕ,
      ∃ a : Fin (S j).mesh.n,
        (S j).parent a = i ∧ x ∈ ((S j).mesh.T a).cell := by
  filter_upwards [(ae_unique_original_cell R).filter_mono
    (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (R.mesh.T i).compactCell.measurableSet] with x hx hxi
  intro j
  have hxD : x ∈ closure (D : Set (E d)) := by
    rw [R.mesh.cover]
    exact mem_iUnion.mpr ⟨i, hxi⟩
  rw [(S j).mesh.cover] at hxD
  obtain ⟨a, ha⟩ := mem_iUnion.mp hxD
  exact ⟨a, (hx i ((S j).parent a) hxi ((S j).physical_subset a ha)).symm, ha⟩

/-- Any pointwise selection of actual children has vanishing reference
diameter whenever the actual physical maximum diameter tends to zero. -/
theorem reference_diameter_tendsto (R : FixedRealization D)
    (S : ℕ → RawSubdivision R)
    (hfine : Tendsto (fun j => (S j).mesh.maxDiameter) atTop (𝓝 0))
    (a : ∀ j, Fin (S j).mesh.n) :
    Tendsto (fun j => diam ((S j).mesh.T (a j)).refCell) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => diam_nonneg) (fun j => (S j).reference_diameter_le (a j))
  simpa only [mul_zero] using hfine.const_mul (FixedChart.commonChartBound R)

end RitzPk.Completion.Geometry.PersistentFixed
