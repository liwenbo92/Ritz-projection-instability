import RitzPk.Completion.Geometry.ReferenceSimplexMeasure

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.NormalizedReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric

variable {d : ℕ}

/-- A single positive radius precedes the domain, mesh, original cell,
and all later subdivisions. The physical size is the actual cell diameter. -/
theorem exists_reference_geometry_of_normalized_shape (hd : 0 < d)
    (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (M : MappedMesh D) (i : Fin M.n),
        (∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
          (diam (M.T i).cell / L) * dist x y ≤
            dist ((M.T i).forward x) ((M.T i).forward y) ∧
          dist ((M.T i).forward x) ((M.T i).forward y) ≤
            L * diam (M.T i).cell * dist x y) →
        0 < physicalInradius (M.T i).cell →
        diam (M.T i).cell / physicalInradius (M.T i).cell ≤ κ →
        r ≤ physicalInradius (M.T i).refCell ∧
        diam (M.T i).refCell ≤ L ∧
        diam (M.T i).refCell / physicalInradius (M.T i).refCell ≤ L / r := by
  obtain ⟨v,hv,hmeasure⟩ := exists_reference_measure_lower hd L κ hL hκ
  obtain ⟨r,hr,hradius⟩ := exists_uniform_inradius_of_diameter_measure hd
    (AffineSimplexNormalization.referenceBasis d) L v hL hv
  refine ⟨r,hr,?_⟩
  intro D M i hmetric hin hshape
  have hdiam := FixedChart.cell_diameter_pos hd M i
  have hRefDiam := reference_diameter_le_of_normalized_lower M i hL hdiam
    (fun x hx y hy => (hmetric x hx y hy).1)
  have hRefMeasure := hmeasure (M.T i) hdiam
    (fun x hx y hy => (hmetric x hx y hy).2) hin hshape
  have hRefRadius : r ≤ physicalInradius (M.T i).refCell := by
    simpa only [FixedChart.referenceBasis_hull] using
      hradius (FixedChart.referenceBasis M i)
        (by simpa only [FixedChart.referenceBasis_hull] using hRefDiam)
        (by simpa only [FixedChart.referenceBasis_hull] using hRefMeasure)
  have hRefPos : 0 < physicalInradius (M.T i).refCell := hr.trans_le hRefRadius
  refine ⟨hRefRadius,hRefDiam,?_⟩
  exact (div_le_div_of_nonneg_right hRefDiam hRefPos.le).trans
    (div_le_div_of_nonneg_left hL.le hr hRefRadius)

/-- The same radius works for every original cell of every realization
in a uniformly shaped, globally normalized family. The family need not be
finite and its mesh sizes need not tend to zero. -/
theorem exists_family_reference_geometry (hd : 0 < d)
    (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (D : TopologicalSpace.Opens (E d)) {ι : Type*}
        (R : ι → FixedRealization D),
        (∀ j, (R j).mesh.MetricBounds L) →
        (∀ j, (R j).mesh.ShapeBound κ) →
        ∀ j (i : Fin (R j).mesh.n),
          r ≤ physicalInradius ((R j).mesh.T i).refCell ∧
          diam ((R j).mesh.T i).refCell ≤ L ∧
          diam ((R j).mesh.T i).refCell /
            physicalInradius ((R j).mesh.T i).refCell ≤ L / r := by
  obtain ⟨r,hr,hcell⟩ := exists_reference_geometry_of_normalized_shape hd L κ hL hκ
  refine ⟨r,hr,?_⟩
  intro D ι R hmetric hshape j i
  exact hcell D (R j).mesh i ((hmetric j).2 i) (hshape j i).1 (hshape j i).2

end RitzPk.Completion.Geometry.NormalizedReference
