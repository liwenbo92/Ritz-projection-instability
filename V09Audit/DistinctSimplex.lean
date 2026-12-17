import RitzPk.HostV9Transfer
import RitzPk.HostV9Assemble
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

open FixedHostNormalized
set_option maxHeartbeats 900000 in
/-- Transfer with distinct input and host reference simplices. The affine return
uses the very subdivision on which the physical test was obtained. -/
theorem transfer_to_host (hd : 2 ≤ d) (hk : 1 ≤ k) (q A : AffineBasis (Fin (d+1)) ℝ (E d))
    (B₀ : BoundaryFittedMesh Q) (hQ : (Q : Set (E d)) = interior (affineBasisHull q))
    (b : CanonicalHostBounds) (L : ℝ) (hL : 0 < L) :
    ∃ m C κ L₀ : ℝ, 0 < m ∧ 0 < C ∧ 0 < κ ∧ 1 ≤ L₀ ∧
    ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D) (i : Fin R.mesh.n),
      (R.mesh.T i).refCell = affineBasisHull A → Controlled R i L →
    ∃ (H : OuterHostClass Q B₀ L₀) (e : E d ≃ᵃ[ℝ] E d)
      (href : e '' H.host.chart.refCell = (R.mesh.T i).refCell),
      (∀ x, (R.mesh.T i).forward (e x) =
        SuppliedSimilarity.map 0 (diam (R.mesh.T i).cell) (H.host.chart.forward x)) ∧
      SuppliedSimilarity.map 0 (diam (R.mesh.T i).cell) '' (H.host.U : Set (E d)) =
        interior (R.mesh.T i).cell ∧
      ∀ (h s : ℝ) (I : Input Q k b h s), I.boundaryTemplate = B₀ →
      ∃ F : BoundaryFittedMesh H.host.refDomain,
        let N := returnedReferenceMesh R i H.host H.reference_interior e href F
        simplexBoundaryComplex (FixedChart.referenceBasis R.mesh i) ≤ N.complex ∧
        m*h^3/s ≤ N.minDiameter ∧ N.ShapeBound κ ∧
        let U := H.host.U
        let M := Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior
        ∃ (w : TestFunction U ℝ ⊤) (z : H01 U), z ∈ (M.pkStage k).V ∧ Strict z ∧
          (∀ x, 0 ≤ w x) ∧ tsupport (w : E d → ℝ) ⊆ (U : Set (E d)) ∧
          eLpNorm (w : E d → ℝ) ∞ (volume.restrict (U : Set (E d))) = 1 ∧
          s/2 ≤ H01_dirichlet U (H01_test U w) z ∧
          ‖H01_gradient U (H01_test U w)‖ ≤ C*s/h ∧
          ∀ v : FreeMappedProbe M (fun _ => k),
            freeMappedSup v ≠ ⊤ ∧ |freeMappedPair v z| ≤ C*(freeMappedSup v).toReal := by
  letI : NeZero d := ⟨by omega⟩
  let κ := 2 * L^2 * refShape A
  have hκ : 0 < κ := mul_pos (by positivity) (ref_pos A)
  obtain ⟨Cref,Lhost,hCref,hLhost,hhosts⟩ := exists_original_normalized_hosts
    (by omega : 0 < d) q Q B₀ hQ L κ hL hκ
  obtain ⟨m,C,K,hm,hC,hK,go⟩ := lemma_D2 hd hk q B₀ hQ b Lhost hLhost
  refine ⟨m/Cref,C,Cref^2*K,Lhost,div_pos hm hCref,hC,by positivity,hLhost,?_⟩
  intro D R i hA hmetric
  have hshape := host_shape (by omega) hL A R i hA hmetric
  obtain ⟨H,e,he,href,hmap,hphysical⟩ := hhosts D R i hmetric hshape.1 hshape.2
  refine ⟨H,e,href,hmap,hphysical,?_⟩
  intro h s I hi
  obtain ⟨F,hboundary,hFmin,hFshape,hrest⟩ := go H h s I hi
  let Nr := returnedReferenceMesh R i H.host H.reference_interior e href F
  have hNboundary := returnedReference_boundary R i H.host H.reference_interior q
    (outer_reference_hull H q hQ) e href F hboundary
  obtain ⟨heLip,heiLip⟩ := affine_lipschitz_pair e hCref he

  obtain ⟨hNmin,hNshape⟩ := Host.lowShell_affineMesh_minimum_shape F
    (Host.normalized_reference_nonempty H.host H.reference_interior)
    e hCref heLip heiLip hFshape

  refine ⟨F,hNboundary,?_,hNshape,hrest⟩
  rw [show m/Cref*h^3/s = (m*h^3/s)/Cref by ring]
  exact (div_le_div_of_nonneg_right hFmin hCref.le).trans hNmin

end RitzPk.Resolution.V09
end
