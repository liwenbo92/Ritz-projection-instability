import RitzPk.FoldV9Cover
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

namespace Layer
variable {M : BoundaryFittedMesh O} {m : ℕ} (L : Layer Ω O M m)

structure Built (A : Batch Ω L.G) : Prop where
  tags : ∀ i, A.nodes i ∈ L.sets
  affine : ∀ s : (simplicialTopCells M.complex), ∃ i, (A.fixed.mesh.T i).cell = simplicialTopCellHull M.complex s ∧
    A.fixed.mesh.WholeMapAffine i
  prism : ∀ U : Steps.Tile M m, ∃ i, (A.fixed.mesh.T i).cell = L.chart '' U.cell L.r

theorem build : ∃ A : Batch Ω L.G, L.Built A := by
  obtain ⟨A,ht,h⟩ := realize L.data
  refine ⟨A,ht,?_,?_⟩
  · intro s
    obtain ⟨i,hi⟩ := h _ (show L.bed s ∈ L.sets from Or.inl ⟨s,rfl⟩)
    rw [L.bed_cell] at hi
    refine ⟨i,hi,?_⟩
    rcases ht i with ⟨t,he⟩|⟨U,he⟩
    · let X := A.chart i
      refine ⟨(LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp X.A,?_⟩
      intro x hx
      refine (X.agrees hx).trans ?_
      have hu : X.A x ∈ convexHull ℝ (A.nodes i) := by
        rw [← X.full]; exact mem_image_of_mem _ hx
      have hh : convexHull ℝ (A.nodes i) = convexHull ℝ (L.bed t) := congrArg _ he.symm
      rw [hh,bed,← AffineMap.image_convexHull] at hu
      obtain ⟨y,_,hy⟩ := hu
      change L.G (X.A x) = (X.A x).1
      rw [← hy,L.bottom]
      rfl
    obtain ⟨x,hx⟩ := topCellInterior_nonempty M.complex s
    have ho := M.interior_fit s hx
    have hcell : x ∈ L.G '' convexHull ℝ (A.nodes i) := by
      rw [← (A.chart i).cell]
      exact hi.symm.subset (interior_subset hx)
    rw [← he,L.stair_cell] at hcell
    obtain ⟨⟨y,t⟩,hy,rfl⟩ := hcell
    have hb := L.sub U hy
    have e : t = -L.r := L.edge _ hb (subset_closure ho)
    subst t
    rw [L.lower y hb.1] at ho
    exact (hb.1.2 (O.isOpen.interior_eq.symm.subset ho)).elim
  intro U
  obtain ⟨i,hi⟩ := h _ (show U.nodes L.r ∈ L.sets from Or.inr ⟨U,rfl⟩)
  exact ⟨i,hi.trans (L.stair_cell U)⟩

end Layer
end RitzPk.FitV9.Tube.Fold
end
