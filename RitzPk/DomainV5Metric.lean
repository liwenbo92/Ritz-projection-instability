import RitzPk.UnchangedFixed
import RitzPk.Completion.Public.LipschitzR65Assembly
import RitzPk.Completion.Public.RegularFilteredFamilies
import RitzPk.Completion.Public.RegularMovingEndpoints
import RitzPk.Completion.Core.FullSpaceCertificate
import RitzPk.Completion.Public.WeakSecond
import RitzPk.Completion.Public.RegularFrozenIncidence
noncomputable section
set_option autoImplicit false
namespace RitzPk.DomainV5
open Completion Completion.Public Completion.Geometry Completion.Geometry.PersistentFrozen
open Completion.Public.PolynomialHistory.NodalImage Completion.Geometry.FixedChart
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open Completion.Geometry.PersistentReference

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}

def Canonical (M : MappedMesh D) (L : ℝ) : Prop :=
  (normal M).MetricBounds L ∧ (normal M).FaceToFace ∧ (normal M).CompatibleMaps ∧
    (normal M).BoundaryFitted ∧ (∀ i, ((normal M).T i).cell = (M.T i).cell) ∧
    ∀ l, M.pkStage l = (normal M).pkStage l

theorem row_metric (hd : 2 ≤ d) {I : Grid.InitialReservoir R} {S : EnclosedSeed d k}
    (G : PacketBank I S) (A : Completion.Geometry.PersistentFixed.BirthBudget I (G.toSiblingBank hd)) :
    ∃ L : ℝ, 0 < L ∧ ∀ W j, Canonical (raw hd G A W j).mesh L := by
  obtain ⟨_,_,_,κ,_,_,_,hk,h⟩ := exists_geometry_bounds hd G A
  obtain ⟨L,hL,hm⟩ := normal_metric (by omega : 0 < d) hk (commonChartBound_pos R)
  refine ⟨L,hL,?_⟩
  intro W j
  let S := raw hd G A W j
  obtain ⟨hf,hc,hb⟩ := conformity S.realization
  refine ⟨hm S.mesh (h W j).2.2.2 ?_,hf,hc,hb,fun _ => rfl,RegularPhysical.normal_trial_eq _⟩
  intro i
  refine ⟨commonChartBound_pos R,?_⟩
  intro x hx y hy
  rw [S.forward_eq]
  exact (common_biLipschitz R (S.parent i)).2 x (S.referenceInto i hx) y (S.referenceInto i hy)

end RitzPk.DomainV5
