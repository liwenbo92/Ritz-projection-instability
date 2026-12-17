import RitzPk.ResolutionResults
import RitzPk.CanonicalRate
import RitzPk.Completion.Geometry.IntrinsicFreePlacement
import RitzPk.Completion.Geometry.SuppliedChildBounds
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

local instance (priority := high) decEqHostV9 : DecidableEq (E d) :=
  fun a b => Classical.propDecidable (a=b)

def Strict {D : TopologicalSpace.Opens (E d)} (z : H01 D) : Prop :=
  ∃ (U : TopologicalSpace.Opens (E d)) (h : U ≤ D) (u : H01 U),
    IsCompact (closure (U : Set (E d))) ∧ closure (U : Set (E d)) ⊆ (D : Set (E d)) ∧
    z = H01_inclusion h u

theorem strict_core (H : NormalizedHost d)
    (hQ : (H.refDomain:Set (E d))=interior H.chart.refCell)
    (hU : (H.U:Set (E d))=interior H.chart.cell)
    (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
    (p : E d) (hp : p∈interior H.chart.refCell)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (h s c C κR κP : ℝ) (hC : 0≤C)
    (P : PaddedHostData (Host.contractedHost H hQ hF p hp δ hδ hδ1) k h s c C κR κP)
    (F : BoundaryFittedMesh H.refDomain)
    (hcore : ∀ t∈P.signed.sub.refMesh.complex.faces,
      t.image (Host.innerHomothety p δ hδ).toAffineMap∈F.complex.faces)
    (hexterior : ∀ t∈F.complex.faces,
      (∃ u∈P.signed.sub.refMesh.complex.faces,t=u.image (Host.innerHomothety p δ hδ).toAffineMap) ∨
        Disjoint (convexHull ℝ (t:Set (E d)))
          (Host.innerHomothety p δ hδ '' (H.refDomain:Set (E d)))) :
    ∃ Z : PositiveStageCertificate ((Host.subdivisionMesh H F hQ hU hF).pkStage k)
        H.chart.cell (s/4) C,
      ‖H01_gradient H.U (H01_test H.U Z.input)‖≤C*s/h ∧
      Strict (Z.dual.val : H01 H.U) ∧
      ∀ v : FreeMappedProbe (Host.subdivisionMesh H F hQ hU hF) (fun _=>k),
        freeMappedSup v≠⊤ → |freeMappedPair v (Z.dual.val:H01 H.U)|≤C*(freeMappedSup v).toReal := by
  let Hc := Host.contractedHost H hQ hF p hp δ hδ hδ1
  let hDU : Hc.U≤H.U := Host.paddingCore_inside H hQ hU hF p hp δ hδ hδ1
  obtain ⟨free⟩ := mappedTrial_freeRepresentation P.signed.sub.mapped k
  let Ppos := P.positiveCertificate free
  let M := Host.subdivisionMesh H F hQ hU hF
  let z : (M.pkStage k).V := ⟨H01_inclusion hDU (Ppos.dual.val:H01 Hc.U),
    Host.paddingCore_dual_mem H hQ hU hF p hp δ hδ hδ1
      P.signed.sub F hcore hexterior k Ppos.dual⟩
  have hreact : ∀ v : FreeMappedProbe M (fun _=>k),freeMappedSup v≠⊤ →
      |freeMappedPair v (z.val:H01 H.U)|≤C*(freeMappedSup v).toReal :=
    Host.paddingCore_reaction H hQ hU hF p hp δ hδ hδ1 P.signed.sub F hcore
      k (Ppos.dual.val:H01 Hc.U) hC (padded_freeReaction P free)
  let Z : PositiveStageCertificate (M.pkStage k) H.chart.cell (s/4) C := {
    input := affineExtendTest hDU Ppos.input
    support := by
      intro x hx
      rw [H.physEq]
      exact subset_closure (hDU (Ppos.input.tsupport_subset hx))
    nonnegative := Ppos.nonnegative
    unit := (affineExtendTest_eLpNorm hDU Ppos.input ∞).trans Ppos.unit
    dual := z
    signal_bound := by
      change s/4≤|H01_dirichlet H.U (H01_test H.U (affineExtendTest hDU Ppos.input))
        (H01_inclusion hDU (Ppos.dual.val:H01 Hc.U))|
      rw [affineExtendTest_H01]
      simpa only [H01_dirichlet,H01_inclusion_gradient] using! Ppos.signal_bound
    allProbe := by
      obtain ⟨outerFree⟩ := mappedTrial_freeRepresentation M k
      intro v
      have hv : freeMappedSup (outerFree.probe v)≠⊤ := by
        rw [outerFree.sup_eq]
        exact (M.pkStage k).supFinite v
      simpa only [outerFree.pair_eq,outerFree.sup_eq] using! hreact (outerFree.probe v) hv }
  have hstrict : Strict (Z.dual.val : H01 H.U) := by
    refine ⟨Hc.U,hDU,Ppos.dual.val,?_,?_,rfl⟩
    · rw [← Hc.physEq]
      exact Hc.chart.compactCell
    · rw [← Hc.physEq]
      exact Host.affineCore_compact_inside H hF _ (Host.innerHomothety_inside H hp hδ hδ1) hU
  refine ⟨Z,?_,hstrict,hreact⟩
  change ‖H01_gradient H.U (H01_test H.U (affineExtendTest hDU Ppos.input))‖≤_
  rw [affineExtendTest_gradient]
  exact P.positive_energy

end RitzPk.Resolution.V09
