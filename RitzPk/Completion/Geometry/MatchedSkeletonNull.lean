import RitzPk.Completion.Geometry.MatchedBoundaryTransport
import RitzPk.Completion.Geometry.FixedChartTopology
import Mathlib.Topology.MetricSpace.HausdorffDimension

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Matched
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped Topology NNReal ENNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The dimension calculation uses the actual independent mesh vertices.
The empty reference face is treated separately. -/
theorem reference_face_hausdorff_null (hd : 2 ≤ d)
    (M : MappedMesh Ω) (i : Fin M.n) (s : Finset (Fin (d+1)))
    (hs : s.card < d) :
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) (M.referenceFace i s)=0 := by
  classical
  by_cases hne : s.Nonempty
  · let v : s → E d := fun a => M.vertices i a
    have hv : AffineIndependent ℝ v :=
      AffineIndependent.comp_embedding ⟨fun a : s => (a : Fin (d+1)), Subtype.val_injective⟩ (M.independent i)
    have hcard : Fintype.card s=(s.card-1)+1 := by
      rw [Fintype.card_coe]
      have hpos := Finset.card_pos.mpr hne
      omega
    have hrange : Set.range v=M.vertices i '' (s : Set (Fin (d+1))) := by
      ext x
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨a,a.property,rfl⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨⟨a,ha⟩,rfl⟩
    have hrank := hv.finrank_vectorSpan hcard
    rw [hrange] at hrank
    have hrefne : (M.referenceFace i s).Nonempty := by
      obtain ⟨a,ha⟩ := hne
      exact ⟨M.vertices i a,subset_convexHull ℝ _ (mem_image_of_mem _ ha)⟩
    have hdim := Real.Convex.dimH_eq_finrank_vectorSpan
      (convex_convexHull ℝ (M.vertices i '' (s : Set (Fin (d+1))))) hrefne
    rw [← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,hrank] at hdim
    have hlt : dimH (M.referenceFace i s) <
        (((d-1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
      rw [show dimH (M.referenceFace i s)=((s.card-1 : ℕ) : ℝ≥0∞)
        from hdim]
      have hnat : s.card-1 < d-1 := by
        have hpos := Finset.card_pos.mpr hne
        omega
      exact_mod_cast hnat
    simpa only [NNReal.coe_natCast] using
      (hausdorffMeasure_of_dimH_lt (d := ((d-1 : ℕ) : ℝ≥0)) hlt)
  · have hs0 : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [MappedMesh.referenceFace,hs0,Finset.coe_empty,Set.image_empty,
      convexHull_empty,measure_empty]

/-- The prescribed chart is used on its literal closed reference face.
No globally Lipschitz extension of that chart is assumed. -/
theorem physical_face_hausdorff_null (hd : 2 ≤ d)
    (R : FixedRealization Ω) (i : Fin R.mesh.n)
    (s : Finset (Fin (d+1))) (hs : s.card < d) :
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) (R.mesh.physicalFace i s)=0 := by
  have hLip : LipschitzOnWith
      ⟨R.chartBound i,(R.chartBiLipschitz i).1.le⟩ (R.mesh.T i).forward
      (R.mesh.referenceFace i s) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact ((R.chartBiLipschitz i).2 x
      (FixedChart.referenceFace_subset R.mesh i s hx) y
      (FixedChart.referenceFace_subset R.mesh i s hy)).2
  exact hausdorff_image_null hLip (Nat.cast_nonneg _)
    (reference_face_hausdorff_null hd R.mesh i s hs)

theorem originalSkeleton_subset_frontier (P : BoundaryPresentation Ω q) :
    P.originalSkeleton ⊆ frontier (Ω : Set (E d)) := by
  intro x hx
  obtain ⟨i,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨s,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hs,hx⟩ := Set.mem_iUnion.mp hx
  have hface : P.realization.mesh.physicalFace (P.cell i) s ⊆
      P.realization.mesh.physicalFace (P.cell i) (P.face i) := by
    unfold MappedMesh.physicalFace MappedMesh.referenceFace
    apply Set.image_mono
    apply convexHull_mono
    apply Set.image_mono
    exact (Finset.ssubset_iff_subset_ne.mp hs).1
  rw [← P.cover]
  exact Set.mem_iUnion.mpr ⟨i,hface hx⟩

/-- This is the actual source or target proper-face skeleton, not an
exceptional set postulated to make the normal conclusion true. -/
theorem originalSkeleton_hausdorff_null (hd : 2 ≤ d)
    (P : BoundaryPresentation Ω q) :
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) P.originalSkeleton=0 := by
  unfold BoundaryPresentation.originalSkeleton
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro s
  apply measure_iUnion_null
  intro hs
  apply physical_face_hausdorff_null hd P.realization.toFixedRealization (P.cell i) s
  have h := Finset.card_lt_card hs
  simpa only [P.facet i] using h

/-- Both original and target literal proper-face skeletons may be
removed in the exact target coordinates of P11. -/
theorem matched_skeletons_hausdorff_null (hd : 2 ≤ d)
    (P : BoundaryPresentation Ω q)
    {U : TopologicalSpace.Opens (E d)} (Q : BoundaryPresentation U 1)
    (Y : E d ≃ₜ E d) {b : ℝ} (hb : 0 ≤ b)
    (hres : ∀ x ∈ frontier (Ω : Set (E d)),
      ∀ y ∈ frontier (Ω : Set (E d)),
      dist (Y x-x) (Y y-y) ≤ b*dist x y) :
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ))
      (Q.originalSkeleton ∪ Y '' P.originalSkeleton)=0 := by
  exact combined_exception_null Y hb hres (originalSkeleton_subset_frontier P)
    (originalSkeleton_hausdorff_null hd P) (originalSkeleton_hausdorff_null hd Q)

end RitzPk.Completion.Geometry.Matched
