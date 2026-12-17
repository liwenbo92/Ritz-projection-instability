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
theorem insertion (hd : 2 ≤ d) (hk : 1 ≤ k) (q A : AffineBasis (Fin (d+1)) ℝ (E d))
    (B₀ : BoundaryFittedMesh Q) (hQ : (Q : Set (E d)) = interior (affineBasisHull q))
    (b : CanonicalHostBounds) (L : ℝ) (hL : 0 < L) :
    ∃ c C κ L' : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ 0 < κ ∧ 0 < L' ∧
    ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D) (i : Fin R.mesh.n),
      (R.mesh.T i).refCell = affineBasisHull A → Controlled R i L →
    ∀ (h s : ℝ) (I : Input Q k b h s), I.boundaryTemplate = B₀ →
      Nonempty (LocalResult R i k h s c C κ L') := by
  letI : NeZero d := ⟨by omega⟩
  let κ := 2 * L^2 * refShape A
  have hκ : 0 < κ := mul_pos (by positivity) (ref_pos A)
  obtain ⟨Cref,Lhost,hCref,hLhost,hhosts⟩ := exists_original_normalized_hosts
    (by omega : 0 < d) q Q B₀ hQ L κ hL hκ
  obtain ⟨mref,C,κF,a,hmref,hC,hκF,ha,hfill⟩ := strict_filling hd hk q B₀ hQ b Lhost hLhost
  let κref : ℝ := Cref^2*κF
  have hκref : 0 < κref := mul_pos (sq_pos_of_pos hCref) hκF
  obtain ⟨L',hL',hchildren⟩ := children hd hL hκref
  let c := min 1 (mref/(Cref*L))
  refine ⟨c,C,κref,L',lt_min one_pos (div_pos hmref (mul_pos hCref hL)),min_le_left _ _,
    hC,hκref,hL',?_⟩
  intro D R i hA hmetric h s I hi
  have hshape := host_shape (by omega) hL A R i hA hmetric
  have hh : 0 < diam (R.mesh.T i).cell := FixedChart.cell_diameter_pos (by omega) R.mesh i
  obtain ⟨H,e,he,href,hmap,hphysical⟩ := hhosts D R i hmetric hshape.1 hshape.2
  obtain ⟨F,hboundary,hFmin,hFshape,_,Z,hZE,hStrict,hZR⟩ := hfill H h s I hi
  let Nr := returnedReferenceMesh R i H.host H.reference_interior e href F
  have hNboundary := returnedReference_boundary R i H.host H.reference_interior q
    (outer_reference_hull H q hQ) e href F hboundary
  obtain ⟨heLip,heiLip⟩ := affine_lipschitz_pair e hCref he

  obtain ⟨hNmin,hNshape⟩ := Host.lowShell_affineMesh_minimum_shape F
    (Host.normalized_reference_nonempty H.host H.reference_interior)
    e hCref heLip heiLip hFshape

  let old := FixedHost.oneHostReplacement R i Nr hd hNboundary
  let Zplaced := directPlacedCertificate R i H F e href hd hmap hphysical hC.le Z hZR
  have hcell := SuppliedNormalized.outer_cell_return R i H (by omega) hphysical
  let Zfinal : SignedStageCertificate (old.mesh.pkStage k) (R.mesh.T i).cell (s/4) C := {
    input := Zplaced.input
    support := fun _ hx => hcell ▸ Zplaced.support hx
    unit := Zplaced.unit
    dual := Zplaced.dual
    signal_bound := Zplaced.signal_bound
    allProbe := Zplaced.allProbe }
  have hminLocal := replacement_minimum_local (by omega : 0 < d) R i Nr hL hmetric
  have hminRef : (mref*h^3/s)/Cref ≤ Nr.minDiameter :=
    (div_le_div_of_nonneg_right hFmin hCref.le).trans hNmin
  have hhost : c * diam (R.mesh.T i).cell * (h^3/s) ≤ (diam (R.mesh.T i).cell/L)*Nr.minDiameter := by
    have hp := I.hPos
    have hs := I.signalPos.trans_le I.signalLower
    calc
      _ ≤ mref/(Cref*L)*diam (R.mesh.T i).cell*(h^3/s) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le) (by positivity)
      _ = (diam (R.mesh.T i).cell/L)*((mref*h^3/s)/Cref) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hminRef (div_pos hh hL).le
  let W := directPlacedCertificate_interior R i H F e href hd hmap hphysical hC.le Z hZR
  have hpr := placed_reaction (k := k) R i H F e href hd hmap hphysical hC.le
    (Z.dual.val : H01 H.host.U) hZR
  have hpos := directPlacedCertificate_positive R i H F e href hd hmap hphysical hC.le Z hZR
  have hch := hchildren D R i Nr hNboundary hmetric hNshape
  have hw := W.input_support
  refine assemble (k := k) (h := h) (s := s) (c := c) hd R i Nr hNboundary hch Zfinal hw hpos ?_ hpr ?_ ?_
  · have ht := tight_place (Z.dual.val : H01 H.host.U) hStrict 0 hh (placedHost_inside R i H.host 0 hh hphysical)
    have he : (region R i : Set (E d)) =
        (SuppliedSimilarity.imageOpen 0 hh H.host.U : Set (E d)) := hphysical.symm
    rw [he]
    exact ht
  · exact (min_le_min_left _ hhost).trans hminLocal
  · have hexact := directPlacedCertificate_energy R i H F e href hd hmap hphysical hC.le Z hZR
    exact hexact.le.trans <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZE 2)
      (pow_nonneg hh.le _)

end RitzPk.Resolution.V09
