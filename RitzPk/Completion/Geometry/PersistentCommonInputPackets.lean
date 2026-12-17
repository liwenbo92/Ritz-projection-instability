import RitzPk.Completion.Geometry.PersistentCommonInputLocality

/-!
# Frozen normalized H10 packets and exterior-independent placement

A local filling, positive input and whole dual are chosen once from the
original canonical producer. Different exterior histories then reuse
that same packet. Equality is not asserted for two unrelated choices from
an existence theorem. The actual host geometry supplies only the affine
reference embedding and the original physical chart identity.
This is common-input preparation, not the countable catalogue theorem.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentCommonInput
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set Metric MeasureTheory SuppliedFamily SuppliedNormalized PersistentFixed
open scoped Classical Topology ENNReal Distributions

variable {d k : ℕ} {Q Ω : TopologicalSpace.Opens (E d)}
  {B : BoundaryFittedMesh Q} {L : ℝ}

/-- All local source data are retained, including the complete local
free-probe estimate. No exterior mesh occurs in this record. -/
structure FrozenPacket (H : OuterHostClass Q B L)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (k n : ℕ)
    (minimum rho energy normBase signal gamma reaction kappa : ℝ) where
  filling : BoundaryFittedMesh H.host.refDomain
  boundary : simplexBoundaryComplex q≤filling.complex
  minimumReference : minimum*rho^n≤filling.minDiameter
  shapeReference : filling.ShapeBound kappa
  certificate : PositiveStageCertificate
    ((Host.subdivisionMesh H.host filling H.reference_interior
      H.physicalInterior H.mapsInterior).pkStage k)
    H.host.chart.cell (signal*gamma^n) reaction
  energyNorm : ‖H01_gradient H.host.U (H01_test H.host.U certificate.input)‖≤
    energy*normBase^n
  freeReaction : ∀v : FreeMappedProbe
      (Host.subdivisionMesh H.host filling H.reference_interior H.physicalInterior H.mapsInterior)
      (fun _=>k),freeMappedSup v≠⊤ →
    |freeMappedPair v (certificate.dual.val:H01 H.host.U)|≤reaction*(freeMappedSup v).toReal

/-- The whole normalized-host bank is selected before any embedding in
an exterior history. A caller reuses the returned `packet H n` literally. -/
structure FrozenBank (S : EnclosedSeed d k) (L : ℝ) where
  (minimum rho energy normBase signal gamma reaction kappa : ℝ)
  minimum_pos : 0<minimum
  rho_pos : 0<rho
  rho_lt_one : rho<1
  energy_pos : 0<energy
  normBase_gt_one : 1<normBase
  signal_pos : 0<signal
  gamma_gt_one : 1<gamma
  reaction_pos : 0<reaction
  kappa_pos : 0<kappa
  packet : ∀H : OuterHostClass S.geometry.outer (S.geometry.completedMesh 0) L,
    ∀n,FrozenPacket H (canonicalReferenceBasis S) k n
      minimum rho energy normBase signal gamma reaction kappa

/-- The existing original HPOS producer supplies this stronger output:
its local filling and certificate remain available before placement.
The family of choices is frozen as one function, not chosen anew later. -/
theorem frozenBank_of_seed (S : EnclosedSeed d k) (hd : 2≤d) (hk : 1≤k)
    (L : ℝ) (hL : 1≤L) : Nonempty (FrozenBank S L) := by
  obtain ⟨I⟩ := S.canonicalInputs (by omega : 0<k) hd
  obtain ⟨m,E,rho,Benergy,C,kappa,hm,hE,hrho,hrho1,hBenergy,hC,hkappa,
    _hrhoeq,_hBeq,hfill⟩ := uniform_positive_original_fillings S (by omega) I hd L hL
  have packets (H : OuterHostClass S.geometry.outer (S.geometry.completedMesh 0) L)
      (n : ℕ) : Nonempty (FrozenPacket H (canonicalReferenceBasis S) k n
        m rho E Benergy (I.signal/4) I.growth C kappa) := by
    obtain ⟨F,hboundary,hminimum,hshape,Z,henergy,hreaction⟩ := hfill H n
    let Z' : PositiveStageCertificate
        ((Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior).pkStage k)
        H.host.chart.cell ((I.signal/4)*I.growth^n) C := {
      input:=Z.input,support:=Z.support,nonnegative:=Z.nonnegative,unit:=Z.unit
      dual:=Z.dual,signal_bound:=by convert! Z.signal_bound using 1 <;> ring
      allProbe:=Z.allProbe }
    exact ⟨{
      filling:=F,boundary:=hboundary,minimumReference:=hminimum,
      shapeReference:=hshape,certificate:=Z',energyNorm:=henergy,freeReaction:=hreaction }⟩
  exact ⟨{
    minimum:=m,rho:=rho,energy:=E,normBase:=Benergy,signal:=I.signal/4,
    gamma:=I.growth,reaction:=C,kappa:=kappa
    minimum_pos:=hm,rho_pos:=hrho,rho_lt_one:=hrho1,energy_pos:=hE,
    normBase_gt_one:=hBenergy,signal_pos:=div_pos I.signal_pos (by norm_num),
    gamma_gt_one:=I.growth_gt_one,reaction_pos:=hC,kappa_pos:=hkappa,
    packet:=fun H n=>Classical.choice (packets H n) }⟩

/-- These are geometric identities for an actual old host. They carry no
source, dual, reaction estimate, or successful catalogue assumption. -/
structure HostEmbedding (R : FixedRealization Ω) (host : Fin R.mesh.n)
    (H : OuterHostClass Q B L) (delta : ℝ) where
  scale_pos : 0<delta
  reference : E d≃ᵃ[ℝ]E d
  reference_image : reference '' H.host.chart.refCell=(R.mesh.T host).refCell
  forward : ∀x,(R.mesh.T host).forward (reference x)=
    SuppliedSimilarity.map 0 delta (H.host.chart.forward x)
  physical : SuppliedSimilarity.map 0 delta '' (H.host.U:Set (E d))=
    interior (R.mesh.T host).cell

namespace HostEmbedding
variable {H : OuterHostClass Q B L} {delta : ℝ}
  {R : FixedRealization Ω} {host : Fin R.mesh.n}

def inside (A : HostEmbedding R host H delta) :
    SuppliedSimilarity.imageOpen 0 A.scale_pos H.host.U≤Ω :=
  placedHost_inside R host H.host 0 A.scale_pos A.physical

/-- Only the actual host carrier and original forward map are retained.
The other cells and their enumeration may differ arbitrarily. -/
def transfer (A : HostEmbedding R host H delta)
    (R' : FixedRealization Ω) (host' : Fin R'.mesh.n)
    (href : (R.mesh.T host).refCell=(R'.mesh.T host').refCell)
    (hf : (R.mesh.T host).forward=(R'.mesh.T host').forward)
    (hcell : (R.mesh.T host).cell=(R'.mesh.T host').cell) :
    HostEmbedding R' host' H delta where
  scale_pos:=A.scale_pos
  reference:=A.reference
  reference_image:=A.reference_image.trans href
  forward:=by intro x; rw [←hf]; exact A.forward x
  physical:=A.physical.trans (congrArg interior hcell)

/-- The two exterior histories have the same original parent and the
same actual reference host. Literal raw ancestry proves every physical
identity needed to reuse one frozen packet. No chart reselection occurs. -/
def transferRaw {R0 : FixedRealization Ω}
    (S T : RawSubdivision R0) (i : Fin S.mesh.n) (j : Fin T.mesh.n)
    (hparent : S.parent i=T.parent j)
    (href : (S.mesh.T i).refCell=(T.mesh.T j).refCell)
    (A : HostEmbedding S.realization i H delta) : HostEmbedding T.realization j H delta := by
  have hf : (S.mesh.T i).forward=(T.mesh.T j).forward := by
    rw [S.forward_eq i,T.forward_eq j,hparent]
  have hc : (S.mesh.T i).cell=(T.mesh.T j).cell := by
    rw [←FixedChart.forward_image S.mesh i,←FixedChart.forward_image T.mesh j,hf,href]
  exact A.transfer T.realization j href hf hc

end HostEmbedding

namespace FrozenPacket
variable {H : OuterHostClass Q B L}
  {q : AffineBasis (Fin (d+1)) ℝ (E d)} {n : ℕ}
  {minimum rho energy normBase signal gamma reaction kappa : ℝ}
  (P : FrozenPacket H q k n minimum rho energy normBase signal gamma reaction kappa)

section Placement
variable {R : FixedRealization Ω} {host : Fin R.mesh.n} {delta : ℝ}
  (A : HostEmbedding R host H delta) (hd : 2≤d) (hreaction : 0≤reaction)

def placed : SignedStageCertificate
    ((placedMesh R host H.host H.reference_interior P.filling A.reference A.reference_image).pkStage k)
    (SuppliedSimilarity.map 0 delta '' H.host.chart.cell) (signal*gamma^n) reaction :=
  rawPlacedCertificate R host H P.filling A.reference A.reference_image hd A.scale_pos
    A.forward A.physical hreaction P.certificate P.freeReaction

/-- This test lives in the physical open host before any ambient mesh
or its full polynomial space is selected. -/
def localInput : TestFunction (SuppliedSimilarity.imageOpen 0 A.scale_pos H.host.U) ℝ ⊤ :=
  SuppliedSimilarity.test 0 A.scale_pos H.host.U P.certificate.input

/-- The compensation acts on the entire local dual. -/
def localDual : H01 (SuppliedSimilarity.imageOpen 0 A.scale_pos H.host.U) :=
  SuppliedSimilarity.compensated 0 A.scale_pos H.host.U (P.certificate.dual.val:H01 H.host.U)

@[simp] theorem placed_input_eq :
    (P.placed A hd hreaction).input=affineExtendTest A.inside (P.localInput A) := rfl

@[simp] theorem placed_dual_eq :
    ((P.placed A hd hreaction).dual.val:H01 Ω)=H01_inclusion A.inside (P.localDual A) := rfl

theorem placed_input_apply (x : E d) :
    (P.placed A hd hreaction).input x=P.certificate.input (SuppliedSimilarity.inv 0 delta x) := rfl

theorem placed_input_at_map (x : E d) :
    (P.placed A hd hreaction).input (SuppliedSimilarity.map 0 delta x)=P.certificate.input x :=
  SuppliedSimilarity.test_at_map 0 A.scale_pos P.certificate.input x

theorem placed_support_interior :
    tsupport ((P.placed A hd hreaction).input:E d→ℝ)⊆interior (R.mesh.T host).cell := by
  rw [placed_input_eq]
  have hs := extendedTest_support A.inside (P.localInput A)
  change tsupport (affineExtendTest A.inside (P.localInput A):E d→ℝ)⊆
    SuppliedSimilarity.map 0 delta '' (H.host.U:Set (E d)) at hs
  exact hs.trans_eq A.physical

theorem placed_source_supported :
    SupportedDual Ω (H01_test Ω (P.placed A hd hreaction).input)
      (SuppliedSimilarity.imageOpen 0 A.scale_pos H.host.U:Set (E d)) := by
  rw [placed_input_eq]
  exact extendedTest_supported A.inside (P.localInput A)

theorem placed_dual_supported :
    SupportedDual Ω ((P.placed A hd hreaction).dual.val:H01 Ω)
      (SuppliedSimilarity.imageOpen 0 A.scale_pos H.host.U:Set (E d)) := by
  rw [placed_dual_eq]
  exact inclusion_supported A.inside (P.localDual A)

theorem placed_positive : ∀x,0≤(P.placed A hd hreaction).input x := by
  intro x
  rw [placed_input_apply]
  exact P.certificate.nonnegative _

theorem placed_energy :
    ‖H01_gradient Ω (H01_test Ω (P.placed A hd hreaction).input)‖^2≤
      delta^(d-2)*(energy*normBase^n)^2 := by
  change ‖H01_gradient Ω (H01_test Ω
    (rawPlacedCertificate R host H P.filling A.reference A.reference_image hd A.scale_pos
      A.forward A.physical hreaction P.certificate P.freeReaction).input)‖^2≤_
  rw [rawPlacedCertificate_energy]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) P.energyNorm 2)
    (pow_nonneg A.scale_pos.le (d-2))

end Placement

/-- One frozen packet gives literally the same physical test in two
different exterior meshes. This does not compare independent HPOS choices. -/
theorem placed_input_independent
    {R₀ R₁ : FixedRealization Ω} {i₀ : Fin R₀.mesh.n} {i₁ : Fin R₁.mesh.n}
    {delta : ℝ} (A₀ : HostEmbedding R₀ i₀ H delta) (A₁ : HostEmbedding R₁ i₁ H delta)
    (hd : 2≤d) (hreaction : 0≤reaction) :
    (P.placed A₀ hd hreaction).input=(P.placed A₁ hd hreaction).input := rfl

/-- Membership proofs refer to different full spaces, while the entire
ambient H01 dual is exactly equal. No projection or nodal truncation occurs. -/
theorem placed_dual_independent
    {R₀ R₁ : FixedRealization Ω} {i₀ : Fin R₀.mesh.n} {i₁ : Fin R₁.mesh.n}
    {delta : ℝ} (A₀ : HostEmbedding R₀ i₀ H delta) (A₁ : HostEmbedding R₁ i₁ H delta)
    (hd : 2≤d) (hreaction : 0≤reaction) :
    ((P.placed A₀ hd hreaction).dual.val:H01 Ω)=((P.placed A₁ hd hreaction).dual.val:H01 Ω) := rfl

end FrozenPacket

end RitzPk.Completion.Geometry.PersistentCommonInput
