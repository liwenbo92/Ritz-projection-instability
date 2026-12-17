import RitzPk.Completion.Geometry.PersistentFixedHost
import RitzPk.Completion.Geometry.PersistentReferenceRawSubdivision

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set Metric MeasureTheory SuppliedFamily SuppliedNormalized
open scoped Classical ENNReal Distributions

variable {d k : ℕ} {D Q : TopologicalSpace.Opens (E d)}

section Placement
variable (R : FixedRealization D) (host : Fin R.mesh.n)
  {B : BoundaryFittedMesh Q} {L : ℝ} (H : OuterHostClass Q B L)
  (F : BoundaryFittedMesh H.host.refDomain) (e : E d≃ᵃ[ℝ]E d)
  (href : e '' H.host.chart.refCell=(R.mesh.T host).refCell)
  (hd : 2≤d) {δ : ℝ} (hδ : 0<δ)
  (hmap : ∀x,(R.mesh.T host).forward (e x)=SuppliedSimilarity.map 0 δ (H.host.chart.forward x))
  (hphysical : SuppliedSimilarity.map 0 δ '' (H.host.U:Set (E d))=interior (R.mesh.T host).cell)

include hphysical in
/-- Literal exterior cells miss the true host interior. This argument
needs no invented inverse-interior property of an outer mapped cell. -/
theorem raw_core_or_exterior
    (i : Fin (placedMesh R host H.host H.reference_interior F e href).n) :
    (∃j,placedCoreIndex R host H.host H.reference_interior H.physicalInterior
      H.mapsInterior F e href j=i) ∨
      Disjoint ((placedMesh R host H.host H.reference_interior F e href).T i).cell
        (SuppliedSimilarity.imageOpen 0 hδ H.host.U:Set (E d)) := by
  rcases FixedHost.index_cases R host
    (returnedReferenceMesh R host H.host H.reference_interior e href F) i with
      ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
  · right
    rw [FixedHost.exterior_cell]
    change Disjoint (R.mesh.T a).cell (SuppliedSimilarity.map 0 δ '' (H.host.U:Set (E d)))
    rw [hphysical]
    exact original_exterior_disjoint_interior R host a ha
  · left
    obtain ⟨t,ht⟩ := (Host.referenceAffineTopCell_bijective e F).2 s
    refine ⟨(Host.subdivisionEnumeration F).symm t,?_⟩
    simp only [placedCoreIndex,Equiv.apply_symm_apply,ht]

def rawPlacedCertificate {K : Set (E d)} {s C : ℝ} (hC : 0≤C)
    (P : PositiveStageCertificate
      ((Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior).pkStage k)
      K s C)
    (hreact : ∀v : FreeMappedProbe
      (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
      (fun _=>k),freeMappedSup v≠⊤ →
        |freeMappedPair v (P.dual.val:H01 H.host.U)|≤C*(freeMappedSup v).toReal) :
    SignedStageCertificate ((placedMesh R host H.host H.reference_interior F e href).pkStage k)
      (SuppliedSimilarity.map 0 δ '' K) s C :=
  SuppliedSimilarity.placedCertificate hd 0 hδ
    (placedHost_inside R host H.host 0 hδ hphysical)
    (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
    (placedMesh R host H.host H.reference_interior F e href)
    (placedCoreIndex R host H.host H.reference_interior H.physicalInterior H.mapsInterior F e href)
    (fun _=>e)
    (placedCore_reference R host H.host H.reference_interior H.physicalInterior H.mapsInterior F e href)
    (placedCore_forward R host H.host H.reference_interior H.physicalInterior H.mapsInterior
      F e href 0 (fun x _=>hmap x))
    (raw_core_or_exterior R host H F e href hδ hphysical)
    k hC (SignedStageCertificate.ofPositive P) hreact

theorem rawPlacedCertificate_positive {K : Set (E d)} {s C : ℝ} (hC : 0≤C)
    (P : PositiveStageCertificate
      ((Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior).pkStage k)
      K s C)
    (hreact : ∀v : FreeMappedProbe
      (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
      (fun _=>k),freeMappedSup v≠⊤ →
        |freeMappedPair v (P.dual.val:H01 H.host.U)|≤C*(freeMappedSup v).toReal) :
    ∀x,0≤(rawPlacedCertificate R host H F e href hd hδ hmap hphysical hC P hreact).input x := by
  intro x
  change 0≤P.input (SuppliedSimilarity.inv 0 δ x)
  exact P.nonnegative _

theorem rawPlacedCertificate_energy {K : Set (E d)} {s C : ℝ} (hC : 0≤C)
    (P : PositiveStageCertificate
      ((Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior).pkStage k)
      K s C)
    (hreact : ∀v : FreeMappedProbe
      (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
      (fun _=>k),freeMappedSup v≠⊤ →
        |freeMappedPair v (P.dual.val:H01 H.host.U)|≤C*(freeMappedSup v).toReal) :
    ‖H01_gradient D (H01_test D
      (rawPlacedCertificate R host H F e href hd hδ hmap hphysical hC P hreact).input)‖^2=
      δ^(d-2)*‖H01_gradient H.host.U (H01_test H.host.U P.input)‖^2 :=
  SuppliedSimilarity.placedCertificate_source_energy hd 0 hδ
    (placedHost_inside R host H.host 0 hδ hphysical)
    (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
    (placedMesh R host H.host H.reference_interior F e href)
    (placedCoreIndex R host H.host H.reference_interior H.physicalInterior H.mapsInterior F e href)
    (fun _=>e)
    (placedCore_reference R host H.host H.reference_interior H.physicalInterior H.mapsInterior F e href)
    (placedCore_forward R host H.host H.reference_interior H.physicalInterior H.mapsInterior
      F e href 0 (fun x _=>hmap x))
    (raw_core_or_exterior R host H F e href hδ hphysical)
    k hC (SignedStageCertificate.ofPositive P) hreact

end Placement

/-- Every field is a conclusion of the raw-scale H10 operation below.
The reference mesh and certificate live on the exact same replacement. -/
structure HostInsertion (R : FixedRealization D) (host : Fin R.mesh.n) (k : ℕ)
    (δ : ℝ) (n : ℕ) (a ρ energy normBase signal gamma reaction κref : ℝ) where
  filling : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host)
  boundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤filling.complex
  minimumReference : a*δ*ρ^n≤filling.minDiameter
  shapeReference : filling.ShapeBound κref
  certificate : SignedStageCertificate ((FixedHost.mesh R host filling).pkStage k)
    (R.mesh.T host).cell (signal*gamma^n) reaction
  positive : ∀x,0≤certificate.input x
  energySquared : ‖H01_gradient D (H01_test D certificate.input)‖^2≤
    δ^(d-2)*(energy*normBase^n)^2

/-- The original enclosed seed constructs all canonical inputs. Uniform
HPOS is called before every varying current mesh and host. The only later
hypotheses describe the actual original chart and actual scaled reference
map, not a source, dual, reaction estimate, or successful completion. -/
theorem hostInsertions_of_enclosedSeed (S : EnclosedSeed d k) (hd : 2≤d) (hk : 1≤k)
    (L0 Cref : ℝ) (hL0 : 0<L0) (hCref : 0<Cref) :
    ∃a ρ energy normBase signal gamma reaction κref : ℝ,
      0<a ∧ 0<ρ ∧ ρ<1 ∧ 0<energy ∧ 1<normBase ∧ 0<signal ∧ 1<gamma ∧
      0<reaction ∧ 0<κref ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D)
        (host : Fin R.mesh.n) (δ : ℝ),0<δ →
      ∀e : E d≃ᵃ[ℝ]E d,
        e '' affineBasisHull (canonicalReferenceBasis S)=(R.mesh.T host).refCell →
      ClosedCellBiLipschitz (R.mesh.T host) L0 →
      (∀x y,(δ/Cref)*dist x y≤dist (e x) (e y) ∧
        dist (e x) (e y)≤(δ*Cref)*dist x y) →
      ∀n,Nonempty (HostInsertion R host k δ n a ρ energy normBase signal gamma reaction κref) := by
  obtain ⟨I⟩ := S.canonicalInputs (by omega : 0<k) hd
  let q := canonicalReferenceBasis S
  have hQ := canonicalReference_domain S
  obtain ⟨m,E,ρ,Benergy,Creact,κF,hm,hE,hρ,hρ1,hBenergy,hCreact,hκF,
      _hρeq,_hBeq,hfill⟩ := uniform_positive_original_fillings S (by omega) I hd
    (max 1 (L0*Cref)) (le_max_left _ _)
  refine ⟨m/Cref,ρ,E,Benergy,I.signal/4,I.growth,Creact,Cref^2*κF,
    div_pos hm hCref,hρ,hρ1,hE,hBenergy,div_pos I.signal_pos (by norm_num),
    I.growth_gt_one,hCreact,mul_pos (sq_pos_of_pos hCref) hκF,?_⟩
  intro D R host δ hδ e href hT he n
  let H := rawNormalizedHost R host q S.geometry.outer (S.geometry.completedMesh 0)
    hQ hT hCref hδ e href he
  have hreturn := rawNormalizedHost_reference R host q S.geometry.outer
    (S.geometry.completedMesh 0) hQ hT hCref hδ e href he
  have hmap := rawNormalizedHost_forward R host q S.geometry.outer
    (S.geometry.completedMesh 0) hQ hT hCref hδ e href he
  have hphysical := rawNormalizedHost_interior R host q S.geometry.outer
    (S.geometry.completedMesh 0) hQ hT hCref hδ e href he
  have hcell := rawNormalizedHost_cell R host q S.geometry.outer
    (S.geometry.completedMesh 0) hQ hT hCref hδ e href he
  obtain ⟨F,hboundary,hmin,hshape,Z,hZE,hZR⟩ := hfill H n
  let N := returnedReferenceMesh R host H.host H.reference_interior e hreturn F
  have hNboundary := returnedReference_boundary R host H.host H.reference_interior q
    (outer_reference_hull H q hQ) e hreturn F hboundary
  letI : NeZero d := ⟨by omega⟩
  have hgeom := scaled_affineMesh_bounds F
    (Host.normalized_reference_nonempty H.host H.reference_interior) e hδ hCref he hshape
  have hNmin : (m/Cref)*δ*ρ^n≤N.minDiameter := by
    calc
      _=(δ/Cref)*(m*ρ^n) := by ring
      _≤(δ/Cref)*F.minDiameter := mul_le_mul_of_nonneg_left hmin (div_pos hδ hCref).le
      _≤_ := hgeom.1
  let P := rawPlacedCertificate R host H F e hreturn hd hδ hmap hphysical hCreact.le Z hZR
  let Pfinal : SignedStageCertificate ((FixedHost.mesh R host N).pkStage k)
      (R.mesh.T host).cell ((I.signal/4)*I.growth^n) Creact := {
    input := P.input
    support := by intro x hx; exact hcell ▸ P.support hx
    unit := P.unit
    dual := P.dual
    signal_bound := by convert! P.signal_bound using 1 <;> ring
    allProbe := P.allProbe }
  refine ⟨{
    filling:=N, boundary:=hNboundary, minimumReference:=hNmin,
    shapeReference:=hgeom.2,certificate:=Pfinal,
    positive:=rawPlacedCertificate_positive R host H F e hreturn hd hδ hmap hphysical hCreact.le Z hZR,
    energySquared:=?_ }⟩
  change ‖H01_gradient D (H01_test D P.input)‖^2≤_
  rw [rawPlacedCertificate_energy]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZE 2)
    (pow_nonneg hδ.le (d-2))

end RitzPk.Completion.Geometry.PersistentFixed
