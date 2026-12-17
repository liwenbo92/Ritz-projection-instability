import RitzPk.Completion.Geometry.PersistentReferenceLineage

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement RitzMain.Analysis.ScaleSelection
open Set Metric
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- These constants precede every finite stage and every birth mesh.
The hypotheses are local data about the actual retained birth records,
so an eventual construction must prove them inductively at creation. -/
theorem exists_lineage_reference_bounds (hd : 0 < d) (κbirth : ℝ)
    (hκbirth : 0 < κbirth) :
    ∃ c C κ : ℝ, 0 < c ∧ 0 < C ∧ 0 < κ ∧
      ∀ (R : FixedRealization D) (O : Order R.mesh) (level J : ℕ)
        (L : MeshLineage R O level) (a b rho : ℝ),
        0 ≤ a → 0 ≤ rho → rho ≤ 1 →
        (∀ i,
          0 < physicalInradius (affineBasisHull (L i).birth) ∧
          diam (affineBasisHull (L i).birth) /
            physicalInradius (affineBasisHull (L i).birth) ≤ κbirth ∧
          a*dyadic (L i).birthLevel*rho^(L i).birthStage ≤
            diam (affineBasisHull (L i).birth) ∧
          diam (affineBasisHull (L i).birth) ≤ b*dyadic (L i).birthLevel ∧
          (L i).birthStage ≤ J) →
        ∀ i,
          (c*a)*dyadic level*rho^J ≤ diam (R.mesh.T i).refCell ∧
          diam (R.mesh.T i).refCell ≤ (C*b)*dyadic level ∧
          0 < physicalInradius (R.mesh.T i).refCell ∧
          diam (R.mesh.T i).refCell / physicalInradius (R.mesh.T i).refCell ≤ κ := by
  obtain ⟨c, C, κ, hc, hC, hκ, hdesc⟩ := exists_birth_descendant_bounds hd κbirth hκbirth
  refine ⟨c, C, κ, hc, hC, hκ, ?_⟩
  intro R O level J L a b rho ha hrho hrho1 hbirth i
  have hi := hbirth i
  have h := hdesc (L i).birth hi.1 hi.2.1 (L i).descendant
  rw [(L i).basis_eq] at h
  have hlo := (L i).lower_of_birth ha hc.le hrho hrho1 hi.2.2.2.2 hi.2.2.1 h.1
  have hup := (L i).upper_of_birth hC.le hi.2.2.2.1 h.2.1
  rw [orderedReferenceBasis_hull] at hlo hup h
  exact ⟨hlo,hup,h.2.2.1,h.2.2.2⟩

/-- A raw original-chart subdivision is converted once to actual physical
geometry with the common bound of the first fixed realization. The
number of current cells does not enter this chart constant. -/
theorem raw_physical_bounds (hd : 0 < d) (R : FixedRealization D)
    (S : PersistentFixed.RawSubdivision R) {a b κ : ℝ} (hκ : 0 ≤ κ)
    (hreference : ∀ i,
      a ≤ diam (S.mesh.T i).refCell ∧ diam (S.mesh.T i).refCell ≤ b ∧
      0 < physicalInradius (S.mesh.T i).refCell ∧
      diam (S.mesh.T i).refCell / physicalInradius (S.mesh.T i).refCell ≤ κ) :
    a/FixedChart.commonChartBound R ≤ S.mesh.minDiameter ∧
    S.mesh.maxDiameter ≤ FixedChart.commonChartBound R*b ∧
    S.mesh.ShapeBound (2*(FixedChart.commonChartBound R)^2*κ) := by
  let L := FixedChart.commonChartBound R
  have hL : 0 < L := FixedChart.commonChartBound_pos R
  have hpoint (i : Fin S.mesh.n) :
      a/L ≤ diam (S.mesh.T i).cell ∧ diam (S.mesh.T i).cell ≤ L*b ∧
      0 < physicalInradius (S.mesh.T i).cell ∧
      diam (S.mesh.T i).cell / physicalInradius (S.mesh.T i).cell ≤ 2*L^2*κ := by
    have hc : IsCompact (S.mesh.T i).refCell := Host.chart_ref_compact (S.mesh.T i)
    have hne : ((S.mesh.T i).refCell).Nonempty := by
      rw [← FixedChart.referenceBasis_hull S.mesh i]
      exact (affineBasisHull_interior_nonempty (FixedChart.referenceBasis S.mesh i)).mono interior_subset
    have hsize := FixedChart.image_diameter_bounds (R.mesh.T (S.parent i))
      (FixedChart.common_biLipschitz R (S.parent i)) (S.referenceInto i) hc
    rw [S.original_image i] at hsize
    have hshape := FixedChart.image_shape_bound hd R (S.parent i)
      (S.referenceInto i) hc hne (hreference i).2.2.1 (hreference i).2.2.2
    rw [S.original_image i] at hshape
    have hparent : R.chartBound (S.parent i) ≤ L := FixedChart.chartBound_le_common R (S.parent i)
    have hsquare : (R.chartBound (S.parent i))^2 ≤ L^2 := by
      nlinarith [(R.chartBiLipschitz (S.parent i)).1, hL]
    refine ⟨?_, ?_, hshape.1, ?_⟩
    · exact (div_le_div_of_nonneg_right (hreference i).1 hL.le).trans hsize.1
    · exact hsize.2.trans (mul_le_mul_of_nonneg_left (hreference i).2.1 hL.le)
    · exact hshape.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsquare (by norm_num : (0 : ℝ) ≤ 2)) hκ)
  refine ⟨?_, ?_, fun i => (hpoint i).2.2⟩
  · apply le_csInf S.mesh.diameterValues_nonempty
    rintro _ ⟨i, rfl⟩
    exact (hpoint i).1
  · apply csSup_le S.mesh.diameterValues_nonempty
    rintro _ ⟨i, rfl⟩
    exact (hpoint i).2.1

/-- The family-level constants are selected before the current raw
subdivision, current level, and current cell lineage. Local birth bounds
are the only remaining geometric invariant for a recursive producer. -/
theorem exists_lineage_physical_bounds (hd : 0 < d) (R : FixedRealization D)
    (κbirth : ℝ) (hκbirth : 0 < κbirth) :
    ∃ c C κ : ℝ, 0 < c ∧ 0 < C ∧ 0 < κ ∧
      ∀ (S : PersistentFixed.RawSubdivision R) (O : Order S.mesh) (level J : ℕ)
        (L : MeshLineage S.realization O level) (a b rho : ℝ),
        0 ≤ a → 0 ≤ rho → rho ≤ 1 →
        (∀ i,
          0 < physicalInradius (affineBasisHull (L i).birth) ∧
          diam (affineBasisHull (L i).birth) /
            physicalInradius (affineBasisHull (L i).birth) ≤ κbirth ∧
          a*dyadic (L i).birthLevel*rho^(L i).birthStage ≤
            diam (affineBasisHull (L i).birth) ∧
          diam (affineBasisHull (L i).birth) ≤ b*dyadic (L i).birthLevel ∧
          (L i).birthStage ≤ J) →
        (c*a)*dyadic level*rho^J ≤ S.mesh.minDiameter ∧
        S.mesh.maxDiameter ≤ (C*b)*dyadic level ∧ S.mesh.ShapeBound κ := by
  obtain ⟨c, C, κ, hc, hC, hκ, hreference⟩ := exists_lineage_reference_bounds (D := D) hd κbirth hκbirth
  let L0 := FixedChart.commonChartBound R
  have hL0 : 0 < L0 := FixedChart.commonChartBound_pos R
  refine ⟨c/L0, L0*C, 2*L0^2*κ, div_pos hc hL0, mul_pos hL0 hC, by positivity, ?_⟩
  intro S O level J L a b rho ha hrho hrho1 hbirth
  have h := raw_physical_bounds hd R S hκ.le
    (hreference S.realization O level J L a b rho ha hrho hrho1 hbirth)
  refine ⟨?_, ?_, h.2.2⟩
  · convert h.1 using 1 <;> dsimp only [L0] <;> ring
  · convert h.2.1 using 1 <;> dsimp only [L0] <;> ring

end RitzPk.Completion.Geometry.PersistentReference
