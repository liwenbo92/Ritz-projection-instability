import RitzPk.MassV9Main
import RitzPk.Completion.Core.CompleteNodalAssembly
import RitzPk.Completion.Geometry.SurfaceLipCharts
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

namespace Inter
open FullMappedNodal PolynomialNodal
variable (P : Order R.mesh)
abbrev stage (j : ℕ) := (State.seq P j).S

theorem radius (hd : 0 < d) : ∃ a : ℝ, 0 < a ∧
    ∀ j (i : Fin (stage P j).mesh.n), a * dyadic j ≤
      physicalInradius ((stage P j).mesh.T i).refCell := by
  obtain ⟨a,b,κ,ha,_,hk,h⟩ := Grid.reference_bounds hd R.mesh P
  refine ⟨a/κ,div_pos ha hk,?_⟩
  intro j i
  let S := stage P j
  obtain ⟨N,hN,z,he,hz,_⟩ := (history hd P).direct j i
  let t := Grid.labelIndex R P N hN (S.parent i) z
  have hh : ((Grid.rawMesh R P N hN).T t).refCell = (S.mesh.T i).refCell := by
    rw [← orderedReferenceBasis_hull S.mesh (State.seq P j).order,hz]
    exact Grid.labelIndex_reference _ _ _ _ _ _
  have hs : dyadic j = (N:ℝ)⁻¹ := by rw [he]; simp [dyadic,inv_pow]
  rw [← hh,hs,div_mul_eq_mul_div]
  obtain ⟨_,hl,_,hr,hu⟩ := h N hN ((Grid.enumeration R.mesh P N hN).symm t)
  exact (div_le_iff₀ hk).mpr (hl.trans (((div_le_iff₀ hr).mp hu).trans_eq (mul_comm _ _)))

theorem inverse : ∃ K : ℝ≥0, ∀ j (i : Fin (stage P j).mesh.n),
    LipschitzOnWith K ((stage P j).mesh.T i).inverse ((stage P j).mesh.T i).cell := by
  let k := fun i => Real.toNNReal (R.chartBound i)
  refine ⟨Finset.univ.sup k,?_⟩
  intro j i
  let S := stage P j
  rw [S.inverse_eq]
  exact ((CompatibleNodal.inverse_lipschitzOn R (S.parent i)).mono (S.physical_subset i)).weaken
    (Finset.le_sup (f:=k) (Finset.mem_univ _))

end Inter
end RitzPk.FitV9.Tube.Fold
end
