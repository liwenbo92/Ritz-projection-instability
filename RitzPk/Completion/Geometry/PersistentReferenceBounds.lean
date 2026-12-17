import RitzPk.Completion.Geometry.PersistentReferenceGrid

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference.Grid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Metric
open FixedChart
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

local instance boundsGridLabelFintype (N : ℕ) (hN : 0 < N) :
    Fintype (OrderedGridCellLabel d N hN) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

/-- Every actual top cell is the hull of one actual ordered-grid basis.
This uses surjectivity, never injectivity of the grid-label family. -/
theorem carrier_eq_grid_hull (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N)
    (a : Index M O N hN) :
    ∃ q : OrderedGridCellLabel d N hN,
      carrier M O N hN a = affineBasisHull (bases M O a.1 N hN q) := by
  obtain ⟨q, hq⟩ := basisTopIndex_surj (bases M O a.1 N hN)
    (macroGridBases_inter (orderedReferenceBasis M O a.1) N hN) a.2
  refine ⟨q, ?_⟩
  change simplicialTopCellHull (referenceMesh M O a.1 N hN).complex a.2 = _
  rw [← hq]
  exact basisTopIndex_hull (bases M O a.1 N hN)
    (macroGridBases_inter (orderedReferenceBasis M O a.1) N hN) q

/-- One genuine reference shape and size bound precedes all resolutions
and every original parent cell. -/
theorem reference_bounds (hd : 0 < d) (M : MappedMesh D) (O : PersistentReference.Order M) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧
      ∀ (N : ℕ) (hN : 0 < N) (s : Index M O N hN),
        (carrier M O N hN s).Nonempty ∧
        a * (N : ℝ)⁻¹ ≤ diam (carrier M O N hN s) ∧
        diam (carrier M O N hN s) ≤ b * (N : ℝ)⁻¹ ∧
        0 < physicalInradius (carrier M O N hN s) ∧
        diam (carrier M O N hN s) / physicalInradius (carrier M O N hN s) ≤ κ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨a, b, κ, ha, hb, hκ, hbounds⟩ :=
    exists_macroGridCell_shape_bounds (orderedReferenceBasis M O)
  refine ⟨a, b, κ, ha, hb, hκ, ?_⟩
  intro N hN s
  obtain ⟨q, hq⟩ := carrier_eq_grid_hull M O N hN s
  rw [hq]
  have h := hbounds s.1 N hN q.val.1 q.val.2
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Physical lower and upper diameter bounds and shape are proved on
every literal image cell.  Their constants do not depend on resolution. -/
theorem physical_bounds (hd : 0 < d) (R : FixedRealization D) (O : PersistentReference.Order R.mesh) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧
      ∀ (N : ℕ) (hN : 0 < N) (s : Index R.mesh O N hN),
        a * (N : ℝ)⁻¹ ≤ diam (cell R.mesh O N hN s).cell ∧
        diam (cell R.mesh O N hN s).cell ≤ b * (N : ℝ)⁻¹ ∧
        0 < physicalInradius (cell R.mesh O N hN s).cell ∧
        diam (cell R.mesh O N hN s).cell /
          physicalInradius (cell R.mesh O N hN s).cell ≤ κ := by
  obtain ⟨a, b, κ, ha, hb, hκ, hbounds⟩ := reference_bounds hd R.mesh O
  let L := commonChartBound R
  have hL : 0 < L := commonChartBound_pos R
  refine ⟨a / L, L * b, 2 * L^2 * κ, div_pos ha hL,
    mul_pos hL hb, by positivity, ?_⟩
  intro N hN s
  have href := hbounds N hN s
  have hsize := image_diameter_bounds (R.mesh.T s.1) (common_biLipschitz R s.1)
    (carrier_subset R.mesh O N hN s) (carrier_compact R.mesh O N hN s)
  have hshape := image_shape_bound hd R s.1 (carrier_subset R.mesh O N hN s)
    (carrier_compact R.mesh O N hN s) href.1 href.2.2.2.1 href.2.2.2.2
  have hparent : R.chartBound s.1 ≤ L := chartBound_le_common R s.1
  have hsquare : (R.chartBound s.1)^2 ≤ L^2 := by
    nlinarith [(R.chartBiLipschitz s.1).1, hL]
  refine ⟨?_, ?_, hshape.1, ?_⟩
  · change (a / L) * (N : ℝ)⁻¹ ≤
      diam ((R.mesh.T s.1).forward '' carrier R.mesh O N hN s)
    calc
      _ = (a * (N : ℝ)⁻¹) / L := by ring
      _ ≤ diam (carrier R.mesh O N hN s) / L :=
        div_le_div_of_nonneg_right href.2.1 hL.le
      _ ≤ _ := hsize.1
  · change diam ((R.mesh.T s.1).forward '' carrier R.mesh O N hN s) ≤ _
    exact hsize.2.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left href.2.2.1 hL.le)
  · exact hshape.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsquare (by norm_num : (0 : ℝ) ≤ 2)) hκ.le)

/-- Actual finite minima and maxima inherit the pointwise bounds.
Both extrema are retained, rather than naming an external mesh scale. -/
theorem raw_extrema_bounds (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N)
    {a b : ℝ}
    (hsize : ∀ s : Index R.mesh O N hN,
      a ≤ diam (cell R.mesh O N hN s).cell ∧
      diam (cell R.mesh O N hN s).cell ≤ b) :
    a ≤ (rawMesh R O N hN).minDiameter ∧ (rawMesh R O N hN).maxDiameter ≤ b := by
  constructor
  · apply le_csInf (rawMesh R O N hN).diameterValues_nonempty
    rintro _ ⟨i, rfl⟩
    exact (hsize ((enumeration R.mesh O N hN).symm i)).1
  · apply csSup_le (rawMesh R O N hN).diameterValues_nonempty
    rintro _ ⟨i, rfl⟩
    exact (hsize ((enumeration R.mesh O N hN).symm i)).2

/-- Uniform bounds for the actual raw MappedMesh, including its genuine
physical shape bound and its actual two mesh extrema. -/
theorem raw_uniform_bounds (hd : 0 < d) (R : FixedRealization D) (O : PersistentReference.Order R.mesh) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧
      ∀ (N : ℕ) (hN : 0 < N),
        a * (N : ℝ)⁻¹ ≤ (rawMesh R O N hN).minDiameter ∧
        (rawMesh R O N hN).maxDiameter ≤ b * (N : ℝ)⁻¹ ∧
        (rawMesh R O N hN).ShapeBound κ := by
  obtain ⟨a, b, κ, ha, hb, hκ, hbounds⟩ := physical_bounds hd R O
  refine ⟨a, b, κ, ha, hb, hκ, ?_⟩
  intro N hN
  have he := raw_extrema_bounds R O N hN (fun s =>
    ⟨(hbounds N hN s).1, (hbounds N hN s).2.1⟩)
  exact ⟨he.1, he.2, fun i => (hbounds N hN ((enumeration R.mesh O N hN).symm i)).2.2⟩

end RitzPk.Completion.Geometry.PersistentReference.Grid
