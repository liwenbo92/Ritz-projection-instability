import RitzPk.Completion.Geometry.SuppliedFamilyPreparation
import RitzPk.Completion.Geometry.FixedHostReplacementGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open FixedHost NormalizedReference
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
variable (R : FixedRealization Ω) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (referenceOpen R.mesh host))

theorem reference_minimum_nonneg : 0≤N.minDiameter := by
  obtain ⟨s,hs⟩ := (N.minDiameter_isLeast (referenceOpen_nonempty R.mesh host)).1
  rw [← hs]
  exact diam_nonneg

/-- The first term is the complete old minimum, even when a different
old cell supplies it. The second term is derived from every actual
reference top cell of the given filling. -/
theorem replacement_minimum_lower (hd : 0<d) {L : ℝ}
    (hmetric : R.mesh.MetricBounds L) :
    min R.mesh.minDiameter (diam (R.mesh.T host).cell/L*N.minDiameter)≤
      (mesh R host N).minDiameter := by
  apply minimumLower R host N
  intro s
  have hH : 0<diam (R.mesh.T host).cell := FixedChart.cell_diameter_pos hd R.mesh host
  have hRef : N.minDiameter≤diam (simplicialTopCellHull N.complex s) :=
    (N.minDiameter_isLeast (referenceOpen_nonempty R.mesh host)).2 ⟨s,rfl⟩
  have hb := image_diameter_bounds_of_two_constants (R.mesh.T host)
    (div_pos hH hmetric.1) (mul_pos hmetric.1 hH) (hmetric.2 host)
    (referenceCarrier_subset R host N s) (simplicialTopCellHull_isCompact _ _)
  exact (mul_le_mul_of_nonneg_left hRef (div_pos hH hmetric.1).le).trans hb.1

/-- Any selected host is at least the actual prepared minimum. A
reference budget therefore yields this actual final physical minimum,
without an additional coarse-host size hypothesis. -/
theorem replacement_minimum_of_reference_budget (hd : 0<d) {L r : ℝ}
    (hmetric : R.mesh.MetricBounds L) (hr : 0≤r) (hreference : r≤N.minDiameter) :
    R.mesh.minDiameter*min 1 (r/L)≤(mesh R host N).minDiameter := by
  have hmin : 0≤R.mesh.minDiameter := (FixedChart.diameters_pos hd R.mesh).1.le
  have hH := (FixedChart.cell_diameter_bounds R.mesh host).1
  have hrL : 0≤r/L := div_nonneg hr hmetric.1.le
  apply le_trans _ (replacement_minimum_lower R host N hd hmetric)
  apply le_min
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 (r/L)) hmin
  · calc
      _ ≤ R.mesh.minDiameter*(r/L) := mul_le_mul_of_nonneg_left (min_le_right 1 (r/L)) hmin
      _ ≤ diam (R.mesh.T host).cell*(r/L) := mul_le_mul_of_nonneg_right hH hrL
      _ = (diam (R.mesh.T host).cell/L)*r := by ring
      _ ≤ (diam (R.mesh.T host).cell/L)*N.minDiameter :=
        mul_le_mul_of_nonneg_left hreference (div_nonneg diam_nonneg hmetric.1.le)

/-- Uniform physical shape on the actual mixed mesh. The two finite
families are retained separately; no reference shape is substituted for
physical shape. -/
theorem replacement_shape (hd : 0<d) {L κold κref : ℝ}
    (hmetric : R.mesh.MetricBounds L) (hold : R.mesh.ShapeBound κold)
    (hκref : 0<κref) (hreference : N.ShapeBound κref) :
    (mesh R host N).ShapeBound (max κold (2*L^2*κref)) := by
  intro j
  rcases index_cases R host N j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · rw [exterior_cell]
    exact ⟨(hold i).1,(hold i).2.trans (le_max_left _ _)⟩
  · rw [inserted_cell]
    have hH : 0<diam (R.mesh.T host).cell := FixedChart.cell_diameter_pos hd R.mesh host
    have hne : (simplicialTopCellHull N.complex s).Nonempty := by
      obtain ⟨x,hx⟩ := N.complex.nonempty_of_mem_faces s.property.1
      exact ⟨x,subset_convexHull ℝ _ hx⟩
    have hb := image_shape_bound_of_two_constants hd R host
      (div_pos hH hmetric.1) (mul_pos hmetric.1 hH) hκref (hmetric.2 host)
      (referenceCarrier_subset R host N s) (simplicialTopCellHull_isCompact _ _) hne
      (hreference s).1 (hreference s).2
    have he : (2*(L*diam (R.mesh.T host).cell)/(diam (R.mesh.T host).cell/L))*κref=
        2*L^2*κref := by field_simp [hmetric.1.ne',hH.ne'] <;> ring
    have hs : diam ((R.mesh.T host).forward '' simplicialTopCellHull N.complex s)/
        physicalInradius ((R.mesh.T host).forward '' simplicialTopCellHull N.complex s)≤
          2*L^2*κref := by simpa only [he] using hb.2
    refine ⟨hb.1,?_⟩
    exact hs.trans (le_max_right _ _)

end RitzPk.Completion.Geometry.SuppliedFamily
