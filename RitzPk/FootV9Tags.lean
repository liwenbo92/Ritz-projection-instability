import RitzPk.FootV9Vertex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open scoped Classical Topology NNReal ContDiff
variable {n m : ℕ} {D O : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O} {L : Layer D O M m} {A : Batch D L.G}
attribute [local instance] ord
namespace Foot

theorem recover {G : (E (n+1)) × ℝ → (E (n+1))} {S T : Set ((E (n+1)) × ℝ)}
    (X : Chart G S) (h : T ⊆ S) (he : G '' convexHull ℝ S = G '' convexHull ℝ T) :
    S ⊆ T := by
  obtain ⟨s,hs⟩ := X.part h
  have ht : X.T.T.cell = X.T.face s := by rw [Chart.face_image,hs,← he,X.cell]
  intro z hz
  rw [← X.vertices] at hz
  obtain ⟨k,rfl⟩ := hz
  have hx : X.T.basis k ∈ X.T.T.refCell := by
    rw [← X.T.hull]
    exact subset_convexHull ℝ _ (mem_range_self k)
  obtain ⟨y,hy,he'⟩ := ht.subset (X.T.T.mapsForward hx)
  have heq := X.T.inj (X.T.ref_sub _ hy) hx he'
  subst y
  have hk := (X.T.basis.ind.mem_affineSpan_iff k (s : Set (Fin (n+2)))).mp (convexHull_subset_affineSpan _ hy)
  rw [← hs]
  exact mem_image_of_mem X.A (mem_image_of_mem X.T.basis hk)

theorem indexed (Y : L.Start A) (U : Steps.Tile M m) : ∃ i, A.nodes i = U.nodes L.r := by
  obtain ⟨i,hi⟩ := Y.built.prism U
  have he : L.G '' convexHull ℝ (A.nodes i) = L.G '' convexHull ℝ (U.nodes L.r) :=
    (A.chart i).cell.symm.trans (hi.trans (L.stair_cell U).symm)
  have hu : U.nodes L.r ∈ L.sets := Or.inr ⟨U,rfl⟩
  have hc := L.data.common _ (Y.built.tags i) _ hu
  rw [← he,inter_self] at hc
  refine ⟨i,Subset.antisymm ?_ ?_⟩
  · exact (recover (A.chart i) inter_subset_left hc).trans inter_subset_right
  exact (recover (L.stair_chart U).some inter_subset_right (he.symm.trans hc)).trans inter_subset_left

end Foot
end RitzPk.FitV9.Tube.Fold
end
