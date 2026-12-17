import RitzPk.FinishV9Main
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

theorem signs (e : Family d d) (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ T : Tests d, ∀ x y : E d, PreservesComparisons T x y →
      ∀ s : Set (Fin (d+1)), val e x ∈ convexHull ℝ (b '' s) →
        val e y ∈ convexHull ℝ (b '' s) := by
  have ex (i : Fin (d+1)) : ∃ f : Expr (E d), ∀ x, f.eval x = b.coord i (val e x) := by
    let A := b.coord i
    obtain ⟨f,hf⟩ := expr_comp e (.leaf ⟨A.linear.toContinuousLinearMap,A 0⟩)
    refine ⟨f,fun x => (hf x).trans ?_⟩
    change A.linear (val e x) + A 0 = A (val e x)
    simpa using (A.map_vadd (0 : E d) (val e x)).symm
  choose f hf using ex
  let T := Finset.univ.biUnion fun i => checks (f i) (literal 0)
  have hu (i) : checks (f i) (literal 0) ⊆ T :=
    fun t ht => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩
  refine ⟨T,?_⟩
  intro x y h s hx
  rw [mem_vertex_face_iff,b.convexHull_eq_nonneg_coord,mem_setOf_eq] at hx ⊢
  constructor
  · intro i
    have hh := (transfer h _ _ (hu i)).2
    rw [literal_eval,literal_eval,hf,hf] at hh
    exact hh (hx.1 i)
  intro i hi
  have hh := transfer_eq h _ _ (hu i)
  rw [literal_eval,literal_eval,hf,hf] at hh
  exact hh (hx.2 i hi)

theorem tests (P : BoundaryPresentation Ω q) (e : Family d d) :
    ∃ T : Tests d, familyTests e ⊆ T ∧ ∀ i, ∀ x ∈ val e ⁻¹' Refinement.refFace P i,
      ∀ y, PreservesComparisons T x y → y ∈ val e ⁻¹' Refinement.refFace P i := by
  choose U hU using fun i : Fin P.count =>
    signs e (CompatibleNodal.referenceBasis P.realization.mesh (P.cell i))
  refine ⟨familyTests e ∪ Finset.univ.biUnion U,Finset.subset_union_left,?_⟩
  intro i x hx y hy
  exact hU i x y (fun t ht => hy t (Finset.mem_union.mpr (Or.inr
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩)))) (P.face i) hx

end Route
end RitzPk.FitV9.Tube.Fold
end
