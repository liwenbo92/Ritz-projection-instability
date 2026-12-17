import RitzPk.Completion.Geometry.PersistentCommonInputPackets

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentCommonInput
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set Metric MeasureTheory SuppliedFamily SuppliedNormalized PersistentFixed
open scoped Classical Topology ENNReal Distributions

variable {d k : ℕ} {Q Ω : TopologicalSpace.Opens (E d)}
  {B : BoundaryFittedMesh Q} {L : ℝ}

/-- The existing raw normalization produces the actual embedding. It
does not pick a source: the bank's frozen packet is chosen separately. -/
def normalizedEmbedding (R : FixedRealization Ω) (host : Fin R.mesh.n)
    (q : AffineBasis (Fin (d+1)) ℝ (E d))
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (hQ : (Q:Set (E d))=interior (affineBasisHull q))
    {L0 C delta : ℝ} (hT : ClosedCellBiLipschitz (R.mesh.T host) L0)
    (hC : 0<C) (hdelta : 0<delta) (e : E d≃ᵃ[ℝ]E d)
    (href : e '' affineBasisHull q=(R.mesh.T host).refCell)
    (he : ∀x y,(delta/C)*dist x y≤dist (e x) (e y) ∧
      dist (e x) (e y)≤(delta*C)*dist x y) :
    HostEmbedding R host (rawNormalizedHost R host q Q B hQ hT hC hdelta e href he) delta where
  scale_pos:=hdelta
  reference:=e
  reference_image:=rawNormalizedHost_reference R host q Q B hQ hT hC hdelta e href he
  forward:=rawNormalizedHost_forward R host q Q B hQ hT hC hdelta e href he
  physical:=rawNormalizedHost_interior R host q Q B hQ hT hC hdelta e href he

namespace FrozenPacket
variable {H : OuterHostClass Q B L}
  {q : AffineBasis (Fin (d+1)) ℝ (E d)} {n : ℕ}
  {minimum rho energy normBase signal gamma reaction kappa : ℝ}
  (P : FrozenPacket H q k n minimum rho energy normBase signal gamma reaction kappa)
  {R : FixedRealization Ω} {host : Fin R.mesh.n} {delta : ℝ}
  (A : HostEmbedding R host H delta) (hd : 2≤d) (hreaction : 0≤reaction)

theorem placed_H01_input :
    H01_test Ω (P.placed A hd hreaction).input=
      H01_inclusion A.inside
        (H01_test (SuppliedSimilarity.imageOpen 0 A.scale_pos H.host.U) (P.localInput A)) := by
  rw [placed_input_eq,affineExtendTest_H01]

section Return
variable (hQ : (Q:Set (E d))=interior (affineBasisHull q))
  {Cref : ℝ} (hCref : 0<Cref)
  (hmetric : ∀x y,(delta/Cref)*dist x y≤dist (A.reference x) (A.reference y) ∧
    dist (A.reference x) (A.reference y)≤(delta*Cref)*dist x y)

/-- This is the same concrete H10 return operation as the persistent
bank, with its local witness deliberately retained as the argument `P`.
Its new fields are consequences; no stronger original premise is used. -/
def insertion : HostInsertion R host k delta n (minimum/Cref) rho energy normBase
    signal gamma reaction (Cref^2*kappa) := by
  let N := returnedReferenceMesh R host H.host H.reference_interior
    A.reference A.reference_image P.filling
  have hboundary := returnedReference_boundary R host H.host H.reference_interior q
    (outer_reference_hull H q hQ) A.reference A.reference_image P.filling P.boundary
  letI : NeZero d := ⟨by omega⟩
  have hgeom := scaled_affineMesh_bounds P.filling
    (Host.normalized_reference_nonempty H.host H.reference_interior)
    A.reference A.scale_pos hCref hmetric P.shapeReference
  have hminimum : (minimum/Cref)*delta*rho^n≤N.minDiameter := by
    calc
      _=(delta/Cref)*(minimum*rho^n) := by ring
      _≤(delta/Cref)*P.filling.minDiameter :=
        mul_le_mul_of_nonneg_left P.minimumReference (div_pos A.scale_pos hCref).le
      _≤_ := hgeom.1
  let Z := P.placed A hd hreaction
  let Zfinal : SignedStageCertificate ((FixedHost.mesh R host N).pkStage k)
      (R.mesh.T host).cell (signal*gamma^n) reaction := {
    input:=Z.input
    support:=fun x hx=>interior_subset (P.placed_support_interior A hd hreaction hx)
    unit:=Z.unit,dual:=Z.dual,signal_bound:=Z.signal_bound,allProbe:=Z.allProbe }
  exact {
    filling:=N,boundary:=hboundary,minimumReference:=hminimum,shapeReference:=hgeom.2,
    certificate:=Zfinal,positive:=P.placed_positive A hd hreaction,
    energySquared:=P.placed_energy A hd hreaction }

@[simp] theorem insertion_filling :
    (P.insertion A hd hreaction hQ hCref hmetric).filling=
      returnedReferenceMesh R host H.host H.reference_interior
        A.reference A.reference_image P.filling := rfl

@[simp] theorem insertion_input_eq :
    (P.insertion A hd hreaction hQ hCref hmetric).certificate.input=
      affineExtendTest A.inside (P.localInput A) := rfl

@[simp] theorem insertion_dual_eq :
    ((P.insertion A hd hreaction hQ hCref hmetric).certificate.dual.val:H01 Ω)=
      H01_inclusion A.inside (P.localDual A) := rfl

theorem insertion_input_apply (x : E d) :
    (P.insertion A hd hreaction hQ hCref hmetric).certificate.input x=
      P.certificate.input (SuppliedSimilarity.inv 0 delta x) := rfl

theorem insertion_support_interior :
    tsupport ((P.insertion A hd hreaction hQ hCref hmetric).certificate.input:E d→ℝ)⊆
      interior (R.mesh.T host).cell := P.placed_support_interior A hd hreaction

theorem insertion_source_supported :
    SupportedDual Ω
      (H01_test Ω (P.insertion A hd hreaction hQ hCref hmetric).certificate.input)
      (interior (R.mesh.T host).cell) := by
  have h := P.placed_source_supported A hd hreaction
  change SupportedDual Ω
    (H01_test Ω (P.placed A hd hreaction).input)
    (SuppliedSimilarity.map 0 delta '' (H.host.U:Set (E d))) at h
  exact A.physical ▸ h

theorem insertion_dual_supported :
    SupportedDual Ω
      ((P.insertion A hd hreaction hQ hCref hmetric).certificate.dual.val:H01 Ω)
      (interior (R.mesh.T host).cell) := by
  have h := P.placed_dual_supported A hd hreaction
  change SupportedDual Ω ((P.placed A hd hreaction).dual.val:H01 Ω)
    (SuppliedSimilarity.map 0 delta '' (H.host.U:Set (E d))) at h
  exact A.physical ▸ h

end Return

/-- The ordinary return bounds, original-map choices and exterior mesh
may differ, but the same frozen local packet is placed at the same scale. -/
theorem insertion_input_independent
    {R₀ R₁ : FixedRealization Ω} {i₀ : Fin R₀.mesh.n} {i₁ : Fin R₁.mesh.n}
    (A₀ : HostEmbedding R₀ i₀ H delta) (A₁ : HostEmbedding R₁ i₁ H delta)
    (hQ : (Q:Set (E d))=interior (affineBasisHull q))
    {C₀ C₁ : ℝ} (hC₀ : 0<C₀) (hC₁ : 0<C₁)
    (hm₀ : ∀x y,(delta/C₀)*dist x y≤dist (A₀.reference x) (A₀.reference y) ∧
      dist (A₀.reference x) (A₀.reference y)≤(delta*C₀)*dist x y)
    (hm₁ : ∀x y,(delta/C₁)*dist x y≤dist (A₁.reference x) (A₁.reference y) ∧
      dist (A₁.reference x) (A₁.reference y)≤(delta*C₁)*dist x y) :
    (P.insertion A₀ hd hreaction hQ hC₀ hm₀).certificate.input=
      (P.insertion A₁ hd hreaction hQ hC₁ hm₁).certificate.input := rfl

theorem insertion_dual_independent
    {R₀ R₁ : FixedRealization Ω} {i₀ : Fin R₀.mesh.n} {i₁ : Fin R₁.mesh.n}
    (A₀ : HostEmbedding R₀ i₀ H delta) (A₁ : HostEmbedding R₁ i₁ H delta)
    (hQ : (Q:Set (E d))=interior (affineBasisHull q))
    {C₀ C₁ : ℝ} (hC₀ : 0<C₀) (hC₁ : 0<C₁)
    (hm₀ : ∀x y,(delta/C₀)*dist x y≤dist (A₀.reference x) (A₀.reference y) ∧
      dist (A₀.reference x) (A₀.reference y)≤(delta*C₀)*dist x y)
    (hm₁ : ∀x y,(delta/C₁)*dist x y≤dist (A₁.reference x) (A₁.reference y) ∧
      dist (A₁.reference x) (A₁.reference y)≤(delta*C₁)*dist x y) :
    ((P.insertion A₀ hd hreaction hQ hC₀ hm₀).certificate.dual.val:H01 Ω)=
      ((P.insertion A₁ hd hreaction hQ hC₁ hm₁).certificate.dual.val:H01 Ω) := rfl

end FrozenPacket

end RitzPk.Completion.Geometry.PersistentCommonInput
