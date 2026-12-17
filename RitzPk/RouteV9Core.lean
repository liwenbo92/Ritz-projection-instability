import RitzPk.RouteV9Trace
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

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

open RitzPk.FitV9.Closed
namespace Route

open AffineExpressions Completion.HighDim.SourceRelative
variable {P : BoundaryPresentation Ω q} {B : Data Ω q N}

attribute [local instance] ord
open Geometry.Staircase

open Refinement
variable {P₀ : BoundaryPresentation D q} {f : E (n+1) → E (n+1)}

theorem flat (S : L.Start A) (i : Fin A.fixed.mesh.n) {x : E (n+1)}
    (hx : x ∈ (A.fixed.mesh.T i).cell) (ho : x ∈ (O' : Set (E (n+1)))) :
    A.fixed.mesh.WholeMapAffine i := by
  rcases S.built.tags i with ⟨t,he⟩|⟨U,he⟩
  · let X := A.chart i
    refine ⟨(LinearMap.fst ℝ (E (n+1)) ℝ).toAffineMap.comp X.A,?_⟩
    intro x hx
    refine (X.agrees hx).trans ?_
    have hu : X.A x ∈ convexHull ℝ (A.nodes i) := by
      rw [← X.full]; exact mem_image_of_mem _ hx
    have hh : convexHull ℝ (A.nodes i) = convexHull ℝ (L.bed t) := congrArg _ he.symm
    rw [hh,Layer.bed,← AffineMap.image_convexHull] at hu
    obtain ⟨y,_,hy⟩ := hu
    change L.G (X.A x) = (X.A x).1
    rw [← hy,L.bottom]
    rfl

  have hcell : x ∈ L.G '' convexHull ℝ (A.nodes i) := by
    rw [← (A.chart i).cell]
    exact hx
  rw [← he,L.stair_cell] at hcell
  obtain ⟨⟨y,t⟩,hy,rfl⟩ := hcell
  have hb := L.sub U hy
  have e : t = -L.r := L.edge _ hb (subset_closure ho)
  subst t
  rw [L.lower y hb.1] at ho
  exact (hb.1.2 (O'.isOpen.interior_eq.symm.subset ho)).elim

structure Kit (P : BoundaryPresentation Ω q) where
  T : ReconstructedBoundaryReference P
  I : Grid.InitialReservoir T.realization
  inside : I.support ⊆ interior T.core
  affine : T.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell)
  ready : Finish.Ready T.realization q

theorem core (S : L.Start A) :
    ∃ K : Set (E (n+1)), IsCompact K ∧ (interior K).Nonempty ∧ K ⊆ (D : Set (E (n+1))) ∧
      K ⊆ (O' : Set (E (n+1))) ∧ S.I.support ⊆ interior K := by
  have hi := S.I.subdivision.physical_subset S.I.cell
  rw [S.parent] at hi
  obtain ⟨δ,hδ,hm⟩ := S.I.support_compact.exists_cthickening_subset_open
    (D.isOpen.inter O'.isOpen) (subset_inter S.I.support_inside (hi.trans S.inside))
  have hb := (self_subset_thickening hδ S.I.support).trans (thickening_subset_interior_cthickening _ _)
  refine ⟨_,S.I.support_compact.cthickening,?_,hm.trans inter_subset_left,hm.trans inter_subset_right,hb⟩
  have hn : (interior (S.I.subdivision.mesh.T S.I.cell).refCell).Nonempty := by
    rw [← orderedReferenceBasis_hull S.I.subdivision.mesh S.I.order S.I.cell]
    exact affineBasisHull_interior_nonempty _
  obtain ⟨x,hx⟩ := hn
  exact ⟨_,hb ((S.I.subdivision.mesh.T S.I.cell).mapsForward (interior_subset hx))⟩

def kit (S : L.Start A) (b : BoundaryTraceRefinement P₀ A.fixed)
    (r : Finish.Ready A.fixed q) : Kit P₀ :=
  let h := (core S).choose_spec
  ⟨⟨A.fixed,b,(core S).choose,h.1,h.2.1,h.2.2.1,fun i hi =>
      flat S i hi.choose_spec.1 (h.2.2.2.1 hi.choose_spec.2)⟩,
    S.I,h.2.2.2.2,by change A.fixed.mesh.WholeMapAffine _; rw [S.parent]; exact S.affine,r⟩

end Route
end RitzPk.FitV9.Tube.Fold
end
