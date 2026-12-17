import RitzPk.HostV9Strict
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
variable {K : Set (E d)} {s C : ℝ}

def region (R : FixedRealization D) (i : Fin R.mesh.n) : TopologicalSpace.Opens (E d) :=
  ⟨interior (R.mesh.T i).cell,isOpen_interior⟩

def Reaction (U : TopologicalSpace.Opens (E d)) (N : MappedMesh D)
    (active : Fin N.n → Prop) (k : ℕ) (z : H01 D) (C : ℝ) : Prop :=
  ∀ v : Probe U N active k,
    eLpNorm (v.value : E d → ℝ) ∞ (volume.restrict (U : Set (E d))) ≠ ⊤ ∧
    |∫ x in (U : Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x)| ≤
      C * (eLpNorm (v.value : E d → ℝ) ∞ (volume.restrict (U : Set (E d)))).toReal

variable {B : BoundaryFittedMesh Q} {L : ℝ}
  (R : FixedRealization D) (host : Fin R.mesh.n)
  (H : OuterHostClass Q B L) (F : BoundaryFittedMesh H.host.refDomain)
  (e : E d ≃ᵃ[ℝ] E d) (href : e '' H.host.chart.refCell = (R.mesh.T host).refCell)
  (hd : 2 ≤ d)
  (hmap : ∀ x, (R.mesh.T host).forward (e x) =
    SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) (H.host.chart.forward x))
  (hphysical : SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) ''
    (H.host.U : Set (E d)) = interior (R.mesh.T host).cell)

include hmap hphysical hd in
theorem placed_reaction (hC : 0 ≤ C) (z : H01 H.host.U)
    (hreact : ∀ v : FreeMappedProbe
      (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
      (fun _ => k), freeMappedSup v ≠ ⊤ →
        |freeMappedPair v z| ≤ C*(freeMappedSup v).toReal) :
    let N := returnedReferenceMesh R host H.host H.reference_interior e href F
    let hr := FixedChart.cell_diameter_pos (by omega) R.mesh host
    let hi := placedHost_inside R host H.host 0 hr hphysical
    Reaction (region R host) (mesh R host N) (fun j => FixedHost.parent R host N j = host)
      k (SuppliedSimilarity.place 0 hr hi z) C := by
  intro N hr hi
  let M := Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior
  let j := placedCoreIndex R host H.host H.reference_interior H.physicalInterior H.mapsInterior F e href
  let A (i : Fin M.n) := (referenceEquiv R host N (j i)).symm.toAffineMap.comp e.toAffineMap
  have hp (i : Fin M.n) : FixedHost.parent R host N (j i) = host :=
    FixedHost.parent_inserted R host N _
  have href' (i : Fin M.n) :
      MapsTo (A i) (M.T i).refCell ((mesh R host N).T (j i)).refCell ∧
      ∀ x ∈ (M.T i).refCell, ((mesh R host N).T (j i)).forward (A i x) =
        SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) ((M.T i).forward x) := by
    have h1 := placedCore_reference R host H.host H.reference_interior H.physicalInterior H.mapsInterior F e href i
    have h2 := coordinates R host N (j i)
    have he (x) (hx : x ∈ (M.T i).refCell) : A i x ∈ ((mesh R host N).T (j i)).refCell := by
      obtain ⟨y,hy,hey⟩ := h2.1.surjOn (h1.mapsTo hx)
      change (referenceEquiv R host N (j i)).symm (e x) ∈ _
      rw [← hey,AffineEquiv.symm_apply_apply]
      exact hy
    refine ⟨fun _ hx => he _ hx,?_⟩
    intro x hx
    rw [h2.2 (he x hx),Function.comp_apply]
    change ((FixedHost.mesh R host N).T (j i)).forward
      (referenceEquiv R host N (j i) ((referenceEquiv R host N (j i)).symm (e x))) = _
    rw [AffineEquiv.apply_symm_apply]
    exact placedCore_forward R host H.host H.reference_interior H.physicalInterior H.mapsInterior
      F e href 0 (fun y _ => hmap y) i x hx
  have hin : SuppliedSimilarity.imageOpen 0 hr H.host.U ≤ region R host := hphysical.subset
  intro v
  have hf := probe_finite (v := v) (by
    intro x hx
    have hx' : x ∈ (R.mesh.T host).cell := interior_subset hx
    rw [FixedHost.insertedCell_cover R host N] at hx'
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx'
    refine ⟨FixedHost.insertedIndex R host N t,FixedHost.parent_inserted R host N t,?_⟩
    rw [mesh_cell,FixedHost.inserted_cell]
    exact ht)
  exact ⟨hf,probe_bound 0 hr hin M (mesh R host N) _ j hp A (fun i => (href' i).1)
    (fun i => (href' i).2) k hd hC z hreact v hf⟩

end RitzPk.Resolution.V09
