import RitzPk.HostV9Metric
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

open FixedHostNormalized

def Children (R : FixedRealization D) (i : Fin R.mesh.n)
    (Y : OneHostReplacement R.mesh) (κ L : ℝ) : Prop :=
  ∀ j, Y.parent j = i →
    (Y.mesh.T j).refCell = affineBasisHull (canonicalBasis d) ∧
    (∃ A : E d ≃ᵃ[ℝ] E d, Y.reference j = A.toAffineMap ∧
      0 < physicalInradius (A '' (Y.mesh.T j).refCell) ∧
      diam (A '' (Y.mesh.T j).refCell) / physicalInradius (A '' (Y.mesh.T j).refCell) ≤ κ) ∧
    ∀ x ∈ (Y.mesh.T j).refCell, ∀ y ∈ (Y.mesh.T j).refCell,
      (diam (Y.mesh.T j).cell/L)*dist x y ≤ dist ((Y.mesh.T j).forward x) ((Y.mesh.T j).forward y) ∧
      dist ((Y.mesh.T j).forward x) ((Y.mesh.T j).forward y) ≤ L*diam (Y.mesh.T j).cell*dist x y

theorem children (hd : 2 ≤ d) {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) :
    ∃ L' : ℝ, 0 < L' ∧
    ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D) (host : Fin R.mesh.n)
      (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))
      (hb : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host) ≤ N.complex),
      Controlled R host L → N.ShapeBound κ →
      Children R host (replacement R host N hd hb) κ L' := by
  obtain ⟨Lr,hLr,hnorm⟩ := AffineSimplexNormalization.exists_uniform_normalization
    (by omega : 0 < d) (canonicalBasis d) κ hκ
  refine ⟨L^2*Lr,by positivity,?_⟩
  intro D R host N hb hm hshape
  have hA : AffineBounds R host N Lr := by
    intro s x y
    have hb := hnorm (physicalTopCellBasis N.complex s)
      (by simpa only [affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using (hshape s).1)
      (by simpa only [affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using (hshape s).2) x y
    simpa only [insertedEquiv,affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using hb
  intro j hj
  change FixedHost.parent R host N j = host at hj
  rcases FixedHost.index_cases R host N j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · exact (hi ((FixedHost.parent_exterior R host N i hi).symm.trans hj)).elim
  · simp only [replacement,mesh_inserted,referenceEquiv_inserted,insertedCell_reference]
    refine ⟨trivial,⟨insertedEquiv R host N s,rfl,?_⟩,?_⟩
    · rw [insertedEquiv_hull]
      exact hshape s
    · rw [← insertedCell_reference R host N s]
      exact host_metric R host N (by omega) hL hLr hm hA s

end RitzPk.Resolution.V09
