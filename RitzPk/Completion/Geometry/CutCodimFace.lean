import RitzPk.Completion.Geometry.FixedChartTopology

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set
open scoped NNReal

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The same closed reference-face data serve for lower faces and
for the zero locus of a nonzero trace on a full facet. -/
theorem cut_reference_face_data (R : FixedRealization D) (i : Fin R.mesh.n)
    (s : Finset (Fin (d+1))) (hne : s.Nonempty) :
    IsCompact (R.mesh.referenceFace i s) ∧
    Module.finrank ℝ (vectorSpan ℝ (R.mesh.referenceFace i s)) = s.card-1 ∧
    LipschitzOnWith ⟨R.chartBound i,(R.chartBiLipschitz i).1.le⟩
      (R.mesh.T i).forward (R.mesh.referenceFace i s) := by
  classical
  let v : s → E d := fun a => R.mesh.vertices i a
  have hv : AffineIndependent ℝ v :=
    AffineIndependent.comp_embedding ⟨fun a : s => (a : Fin (d+1)), Subtype.val_injective⟩ (R.mesh.independent i)
  have hcard : Fintype.card s = (s.card-1)+1 := by
    rw [Fintype.card_coe]
    have hpos := Finset.card_pos.mpr hne
    omega
  have hrange : Set.range v = R.mesh.vertices i '' (s : Set (Fin (d+1))) := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a,a.property,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩
  have hrank := hv.finrank_vectorSpan hcard
  rw [hrange] at hrank
  refine ⟨(s.finite_toSet.image (R.mesh.vertices i)).isCompact_convexHull ℝ,?_,?_⟩
  · unfold MappedMesh.referenceFace
    rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,hrank]
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact ((R.chartBiLipschitz i).2 x
      (FixedChart.referenceFace_subset R.mesh i s hx) y
      (FixedChart.referenceFace_subset R.mesh i s hy)).2

end RitzPk.Completion.Geometry
