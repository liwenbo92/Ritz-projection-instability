import RitzPk.Completion.Geometry.TrialFreeRepresentation
import RitzPk.Completion.Geometry.SupportedPositiveLift
import RitzPk.Completion.Geometry.HostPaddingInterface
import RitzPk.Completion.Geometry.HostPaddedAssembly
import RitzPk.Completion.Geometry.HostCoreClearance
import RitzPk.Completion.Geometry.HostSignedAssembly
import RitzPk.Theorems.MappedEndpoints
import RitzPk.Analysis.MappedRefinement

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped ENNReal Distributions BigOperators
variable {d : ℕ}

/-- Fix the complete reference simplex and boundary mesh before varying
the map. `NormalizedHost` alone does not fix their scale or complexity. -/
structure SignedHostClass (Q : TopologicalSpace.Opens (E d))
    (B : BoundaryFittedMesh Q) (L : ℝ) where
  host : NormalizedHost d
  sameReference : host.refDomain = Q
  sameBoundaryMesh : HEq host.referenceMesh B
  referenceInterior : (Q : Set (E d)) = interior host.chart.refCell
  physicalInterior : (host.U : Set (E d)) = interior host.chart.cell
  mapsInterior : MapsTo host.chart.forward (Q : Set (E d)) (host.U : Set (E d))
  mapsInverseInterior : MapsTo host.chart.inverse (host.U : Set (E d)) (Q : Set (E d))
  metricBound : host.L ≤ L

structure CanonicalHostBounds where
  s₀ : ℝ
  Cm : ℝ
  Cz : ℝ
  Cw : ℝ
  Cr : ℝ
  κ : ℝ
  s₀_pos : 0 < s₀
  Cm_pos : 0 < Cm
  Cz_pos : 0 < Cz
  Cw_pos : 0 < Cw
  Cr_pos : 0 < Cr
  κ_pos : 0 < κ

def coordinateVector (i : Fin d) : E d :=
  WithLp.toLp 2 (fun j => if j = i then 1 else 0)

/-- Literal source (9.2), using the Frobenius square of the actual
Fréchet derivative of the inverse map; no averaged matrix is inverted. -/
def inverseDerivativeOscillation (H : NormalizedHost d)
    (center : E d) (R r : ℝ) : ℝ :=
  (volume (Metric.ball (0 : E d) r)).toReal⁻¹ *
    ∫ t in Metric.ball (0 : E d) r, ∫ x in Metric.ball center (2 * R),
      ∑ i : Fin d, ‖(fderiv ℝ H.chart.inverse (x+t) -
        fderiv ℝ H.chart.inverse x) (coordinateVector i)‖ ^ 2

/-- Explicit derivative-selection output for the low branch. The
center, inverse and derivative are coupled to the actual prescribed map.
The metric perturbation and shell proof still belong to the H10 leaf. -/
structure ActualDerivativeNormalization (H : NormalizedHost d) where
  center : E d
  referenceCenter : E d
  centerInside : center ∈ (H.U : Set (E d))
  referenceInside : referenceCenter ∈ (H.refDomain : Set (E d))
  centerEq : H.chart.forward referenceCenter = center
  derivative : E d ≃L[ℝ] E d
  forwardDerivative : HasFDerivAt H.chart.forward
    derivative.toContinuousLinearMap referenceCenter
  inverseDerivative : HasFDerivAt H.chart.inverse
    derivative.symm.toContinuousLinearMap center
  clearance : ℝ
  clearancePos : 0 < clearance
  referenceBall : Metric.closedBall referenceCenter clearance ⊆ H.chart.refCell

/-- Retain the translated difference with its cutoff factor. Omitting
χ² or reversing the two translates changes the high-branch pairing. -/
def inverseCoordinateDifference (H : NormalizedHost d)
    (i : Fin d) (translation : E d) (χ : E d → ℝ) (x : E d) : ℝ :=
  χ x ^ 2 * (H.chart.inverse (x + translation) i - H.chart.inverse x i)

def translatedDifferenceSource (H : NormalizedHost d)
    (i : Fin d) (translation : E d) (χ : E d → ℝ) (x : E d) : ℝ :=
  inverseCoordinateDifference H i translation χ (x - translation) -
    inverseCoordinateDifference H i translation χ x

/-- Exact target calibration before smoothing. This algebraic piece is
reused in the high branch with X² the actual cutoff difference energy. -/
theorem highBranch_calibration (s X A : ℝ) (hs : 0 < s) (hX : 0 < X)
    (hA : X ^ 2 / 4 ≤ A) : 2 * s ≤ (8 * s / X ^ 2) * A := by
  have hscale : 0 ≤ 8 * s / X ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_left hA hscale
  have he : (8 * s / X ^ 2) * (X ^ 2 / 4) = 2 * s := by
    field_simp [hX.ne']
    ring
  rwa [he] at h

/-- With the actual target-radius gate, the pre-smoothed high-branch
source has essential size at most one half, leaving the unit bump room. -/
theorem highBranch_half_budget (dimension L s r η X : ℝ)
    (hdim : 0 < dimension) (hL : 0 < L) (hs : 0 < s)
    (hη : 0 < η) (hX : 0 < X)
    (hr : r ≤ η ^ 2 / (32 * dimension * L * s))
    (hosc : η ^ 2 ≤ dimension * X ^ 2) :
    (8 * s / X ^ 2) * (2 * L * r) ≤ 1 / 2 := by
  have hden : 0 < 32 * dimension * L * s := by positivity
  have hr' := (le_div_iff₀ hden).mp hr
  have hnum : 32 * L * s * r ≤ X ^ 2 := by
    have hmul : dimension * (32 * L * s * r) ≤ dimension * X ^ 2 := by
      nlinarith [hr', hosc]
    exact (mul_le_mul_iff_right₀ hdim).mp hmul
  -- Keep a single division so the denominator positivity is explicit.
  have hq : (16 * L * s * r) / X ^ 2 ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hX)).mpr
    nlinarith [hnum]
  -- The requested expression is definitionally a different association.
  convert hq using 1 <;> field_simp [hX.ne'] <;> ring

theorem exists_signed_host_completion
    (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (bounds : CanonicalHostBounds) (L : ℝ) (hL : 1 ≤ L) :
    ∃ c C κref κphys : ℝ,
      0 < c ∧ 0 < C ∧ 0 < κref ∧ 0 < κphys ∧
      ∀ H : SignedHostClass Q B L, ∀ h s : ℝ,
      ∀ I : CanonicalHostInput Q k h s bounds.s₀ bounds.Cm bounds.Cz
        bounds.Cw bounds.Cr bounds.κ,
      I.boundaryTemplate = B →
      Nonempty (HostCompletion H.host k h s c C κref κphys) := by

  obtain ⟨c,C,κref,κphys,hc,hC,hκref,hκphys,hcomplete⟩ :=
    Host.exists_signed_host_completion_raw hd k hk Q B
      bounds.s₀ bounds.Cm bounds.Cz bounds.Cw bounds.Cr bounds.κ L
      bounds.s₀_pos bounds.Cm_pos bounds.Cz_pos bounds.Cw_pos
      bounds.Cr_pos bounds.κ_pos hL
  refine ⟨c,C,κref,κphys,hc,hC,hκref,hκphys,?_⟩
  intro H h s I hI
  exact hcomplete H.host H.sameReference H.sameBoundaryMesh
    H.referenceInterior H.physicalInterior H.mapsInterior
    H.mapsInverseInterior H.metricBound h s I hI

/- The unchanged PaddedHostData record is imported from HostPaddingInterface. -/

theorem exists_padded_host_completion
    (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (bounds : CanonicalHostBounds) (L : ℝ) (hL : 1 ≤ L) :
    ∃ c C κref κphys : ℝ,
      0 < c ∧ 0 < C ∧ 0 < κref ∧ 0 < κphys ∧
      ∀ H : SignedHostClass Q B L, ∀ h s : ℝ,
      ∀ I : CanonicalHostInput Q k h s bounds.s₀ bounds.Cm bounds.Cz
        bounds.Cw bounds.Cr bounds.κ,
      I.boundaryTemplate = B →
      Nonempty (PaddedHostData H.host k h s c C κref κphys) := by
  classical

  by_cases hclass : Nonempty (SignedHostClass Q B L)
  · obtain ⟨H₀⟩ := hclass
    have hLpos : 0<L := lt_of_lt_of_le zero_lt_one hL
    have hreference (H : SignedHostClass Q B L) :
        H.host.chart.refCell=closure (Q:Set (E d)) := by
      rw [H.host.refEq,H.sameReference]
    have hQ₀ : (H₀.host.refDomain:Set (E d))=interior H₀.host.chart.refCell := by
      rw [H₀.sameReference]
      exact H₀.referenceInterior
    have hne := Host.normalized_reference_nonempty H₀.host hQ₀
    rw [H₀.sameReference] at hne
    obtain ⟨p,hp⟩ := hne
    let V : Finset (E d) := Finset.univ.image H₀.host.refVertices
    have hV : convexHull ℝ (V:Set (E d))=closure (Q:Set (E d)) := by
      have hv : (V:Set (E d))=range H₀.host.refVertices := by simp [V]
      rw [hv,← H₀.host.refSimplex,hreference H₀]
    have hbody : (Q:Set (E d))=interior (closure (Q:Set (E d))) := by
      rw [← hreference H₀]
      exact H₀.referenceInterior
    have hspace : B.complex.space=convexHull ℝ (V:Set (E d)) := by
      rw [hV]
      exact B.carrier_eq
    have hQV : (Q:Set (E d))=interior (convexHull ℝ (V:Set (E d))) := by
      rw [hV]
      exact hbody
    obtain ⟨r₀,hr₀,hr₀ball⟩ := Metric.mem_nhds_iff.mp (Q.isOpen.mem_nhds hp)
    let r := r₀/2
    have hr : 0<r := half_pos hr₀
    have hballRef : Metric.closedBall p r⊆closure (Q:Set (E d)) := by
      intro x hx
      exact subset_closure (hr₀ball (hx.trans_lt (half_lt_self hr₀)))
    let D := Metric.diam (closure (Q:Set (E d)))
    let δ := Host.paddingContraction r L D
    have hδdata := Host.paddingContraction_bounds hr hLpos
      (show 0≤D from Metric.diam_nonneg)
    have hδ : 0<δ := hδdata.1
    have hδ1 : δ<1 := hδdata.2.1
    have hsmall : δ*D≤r/(16*L^2) := hδdata.2.2
    obtain ⟨a,κC,ha,hκC,hfill⟩ := Host.reference_padding_exists
      (by omega : 0<d) (Host.normalizedReferenceBasis H₀.host)
      V B hspace hQV p hp hδ hδ1
    have hLδ : 1≤L/δ := (le_div_iff₀ hδ).mpr (by
      simpa only [one_mul] using hδ1.le.trans hL)
    obtain ⟨c₁,C₁,κ₁,κP₁,hc₁,hC₁,hκ₁,hκP₁,hsigned⟩ :=
      exists_signed_host_completion hd k hk Q B bounds (L/δ) hLδ
    let rcut := r/(4*L)
    have hrcut : 0<rcut := div_pos hr (mul_pos (by norm_num) hLpos)
    let c := min (δ*c₁) (a*bounds.s₀)
    let C := Host.paddingEnergyConstant (d:=d) C₁ bounds.s₀ rcut hrcut
    let κref := max κ₁ κC
    let κphys := 2*L^2*κref
    have hc : 0<c := lt_min (mul_pos hδ hc₁) (mul_pos ha bounds.s₀_pos)
    have hC : 0<C := Host.paddingEnergyConstant_pos hC₁ hrcut
    have hκref : 0<κref := hκ₁.trans_le (le_max_left _ _)
    have hκphys : 0<κphys := by dsimp [κphys]; positivity
    refine ⟨c,C,κref,κphys,hc,hC,hκref,hκphys,?_⟩
    intro H h s I hIB
    have hrefH := hreference H
    rcases H with ⟨H,hRef,hMesh,hQH,hUH,hFH,hGH,hHL⟩
    cases hRef
    have hMeshEq : H.referenceMesh=B := eq_of_heq hMesh
    subst hMeshEq
    rw [hQH,hUH] at hFH
    rw [hUH,hQH] at hGH
    have hpH : p∈interior H.chart.refCell := hQH ▸ hp
    let Hc := Host.contractedHost H hQH hFH p hpH δ hδ hδ1
    let HcClass : SignedHostClass H.refDomain H.referenceMesh (L/δ) := {
      host := Hc
      sameReference := rfl
      sameBoundaryMesh := HEq.rfl
      referenceInterior := hQH
      physicalInterior := Host.affineCoreCell_interior H hQH hFH
        (Host.innerHomothety p δ hδ) (Host.innerHomothety_inside H hpH hδ hδ1)
      mapsInterior := Host.affineCore_mapsInterior H hQH hFH
        (Host.innerHomothety p δ hδ) (Host.innerHomothety_inside H hpH hδ hδ1)
      mapsInverseInterior := Host.affineCore_mapsInverseInterior H hQH hFH
        (Host.innerHomothety p δ hδ) (Host.innerHomothety_inside H hpH hδ hδ1)
      metricBound := Host.contractedHost_metric_bound H hQH hFH p hpH δ hδ hδ1 hHL }
    obtain ⟨J⟩ := hsigned HcClass h s I hIB
    obtain ⟨F,htrace,hcore,hexterior,hgeometry⟩ := hfill J.sub.refMesh J.sub.boundarySame
    have hb := hgeometry κ₁ J.shapeRef
    have hballH : Metric.closedBall p r⊆H.chart.refCell := by
      rw [hrefH]
      exact hballRef
    have hdiamH : Metric.diam H.chart.refCell≤D := by
      rw [hrefH]
    have hball : Metric.closedBall (H.chart.forward p) (2*rcut)⊆(H.U:Set (E d)) := by
      have he : 2*rcut=r/(2*L) := by
        dsimp [rcut]
        field_simp [hLpos.ne']
        ring
      rw [he]
      exact Host.normalized_closedBall_subset H hUH hFH hr hLpos hHL hballH
    have hcoreBall : Hc.chart.cell⊆Metric.closedBall (H.chart.forward p) (rcut/4) := by
      have he : rcut/4=r/(16*L) := by
        dsimp [rcut]
        field_simp [hLpos.ne']
        ring
      rw [he]
      exact Host.contracted_core_ball H p hpH hr hLpos hHL hdiamH hδ hδ1 hsmall
    exact ⟨Host.paddedHostFromCore hd H hQH hUH hFH hGH L hLpos hHL
      p hpH δ hδ hδ1 rcut hrcut hball hcoreBall k h s bounds.s₀ c₁ C₁ κ₁ κP₁ a κC
      I.hPos I.hLeOne bounds.s₀_pos I.signalLower hc₁ hC₁ hκ₁ ha hκC
      J F htrace hcore hexterior hb.1 hb.2⟩
  · refine ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    intro H h s I hIB
    exact (hclass ⟨H⟩).elim

def PaddedHostData.positiveCertificate {H : NormalizedHost d} {k : ℕ}
    {h s c C κref κphys : ℝ} (P : PaddedHostData H k h s c C κref κphys)
    (free : TrialFreeRepresentation P.signed.sub.mapped k) :
    PositiveStageCertificate (P.signed.sub.mapped.pkStage k) P.outerSupport (s/4) C where
  input := positiveLiftTest H.U P.σ P.signed.w P.cutoff
  support := positiveLift_support H.U P.σ P.signed.w P.cutoff P.outerSupport
    P.outerCompact.isClosed P.sourceOuter P.cutoffOuter
  nonnegative := fun x => (positiveLift_pointwise H.U P.σ P.signed.w P.cutoff
    P.signUnit P.sourceBound P.cutoffRange (fun x hx => P.cutoffOne x (P.sourceCore hx)) x).1
  unit := positiveLift_essential_unit H.U P.σ P.signed.w P.cutoff P.signUnit
    P.sourceBound P.cutoffRange (fun x hx => P.cutoffOne x (P.sourceCore hx)) P.signedPeak
  dual := P.σ • P.signed.z
  signal_bound := by
    have hz := cutoff_pairing_zero H.U (show H01 H.U from P.signed.z.val) P.cutoff P.core
      P.dualCore P.cutoffFlat
    have hp := positiveLift_pairing H.U P.σ P.signed.w P.cutoff
      (show H01 H.U from P.signed.z.val) P.signUnit hz
    change s / 4 ≤ |H01_dirichlet H.U
      (H01_test H.U (positiveLiftTest H.U P.σ P.signed.w P.cutoff))
      (P.σ • (show H01 H.U from P.signed.z.val))|
    rw [hp]
    have ha := le_abs_self (H01_dirichlet H.U (H01_test H.U P.signed.w) P.signed.z.val / 2)
    linarith [P.signed.signal]
  allProbe := by
    intro v
    change |H01_dirichlet H.U v.val (P.σ • (show H01 H.U from P.signed.z.val))| ≤ _
    rw [signed_dual_reaction H.U P.σ (show H01 H.U from P.signed.z.val) v.val P.signUnit]
    have hfin : freeMappedSup (free.probe v) ≠ ⊤ := by
      rw [free.sup_eq]
      exact (P.signed.sub.mapped.pkStage k).supFinite v
    simpa only [free.pair_eq, free.sup_eq] using! P.signed.reaction (free.probe v) hfin

theorem PaddedHostData.positive_energy {H : NormalizedHost d} {k : ℕ}
    {h s c C κref κphys : ℝ} (P : PaddedHostData H k h s c C κref κphys) :
    ‖H01_gradient H.U (H01_test H.U
      (positiveLiftTest H.U P.σ P.signed.w P.cutoff))‖ ≤ C * s / h := by
  have hb := positiveLift_gradient_norm H.U P.σ P.signed.w P.cutoff P.signUnit
  linarith [P.signed.sourceEnergy, P.cutoffEnergy]

end RitzPk.Completion.Geometry
