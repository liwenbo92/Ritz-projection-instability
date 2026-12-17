import RitzPk.Completion.Core.AffineInsertionPlaced
import RitzPk.Completion.Core.AffineInsertionSource

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open scoped Classical BigOperators Distributions ENNReal

variable {n k : ℕ} {D Ω : TopologicalSpace.Opens (E (n+1))}
  {h s s₀ Cm Cz Cw Cr κ : ℝ}

section PlacedDual
variable (I : CanonicalHostInput D k h s s₀ Cm Cz Cw Cr κ)
  (G : letI : Fintype (simplicialTopCells I.mesh.complex) :=
    (simplicialTopCells_finite _ I.mesh.finite_faces).fintype
    ConvexCellCover D (simplicialTopCellHull I.mesh.complex))
  (c : E (n+1)) {r : ℝ} (hr : 0 < r)

/-- The physical r^(2-d) dual is an actual member of the entire placed
mesh space. It has the same H01 value and gradient as the image cover
assembly; only the finite whole-cell enumeration changes. -/
def affineCanonicalPlacedDual :
    simplicialFullPk (affinePlacedOpen c hr D) k (affinePlacedMesh I.mesh c hr).complex := by
  letI : Fintype (simplicialTopCells I.mesh.complex) :=
    (simplicialTopCells_finite _ I.mesh.finite_faces).fintype
  exact affinePlacedCoverFullPk I.mesh c hr G
    (affineCompensatedSimilarity G (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne'
      (fun _ => k) I.z)

/-- Both actual AE partitions are derived from the actual boundary-fitted
meshes. The canonical mixed signal is preserved with its original sign. -/
theorem affineCanonicalPlacedDual_signal (hd : 2 ≤ n+1) :
    H01_dirichlet (affinePlacedOpen c hr D)
      (H01_test _ (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1)))
        c hr.ne' D I.w)) (affineCanonicalPlacedDual I G c hr : H01 _) = s := by
  letI : Fintype (simplicialTopCells I.mesh.complex) :=
    (simplicialTopCells_finite _ I.mesh.finite_faces).fintype
  exact (affineCompensatedSimilarity_signal hd G
    (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr (fun _ => k)
    (boundaryFittedTopCells_aeDisjoint I.mesh) (affinePlacedCells_aeDisjoint I.mesh c hr)
    I.w I.z).trans I.actualSignal

/-- The complete free tuple space is retained. No local H01 or zero
boundary condition is imposed on p, and the original reaction constant
survives compensation and exact reindexing. -/
theorem affineCanonicalPlacedDual_freeReaction (hd : 2 ≤ n+1)
    (p : matchedLocalPk
      (fun _ : simplicialTopCells (affinePlacedMesh I.mesh c hr).complex => k)
      (simplicialTopCellHull (affinePlacedMesh I.mesh c hr).complex))
    (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ i x, x ∈ simplicialTopCellHull (affinePlacedMesh I.mesh c hr).complex i →
      |(p.val i).val x| ≤ B) :
    |affineLocalPairing (affinePlacedMesh I.mesh c hr) p
      (affineCanonicalPlacedDual I G c hr : H01 _)| ≤ Cr*B := by
  letI : Fintype (simplicialTopCells I.mesh.complex) :=
    (simplicialTopCells_finite _ I.mesh.finite_faces).fintype
  rw [← affinePlacedFreeProbe_pairing I.mesh c hr p]
  refine affineCompensatedSimilarity_freeReaction hd G
    (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr (fun _ => k) I.z Cr
    (fun q A hA hq => I.fullReaction q A hA hq) (affinePlacedFreeProbe I.mesh c hr p) B hB ?_
  intro i x hx
  exact hp (affinePlacedTopCell I.mesh c hr i) x (by
    rw [affinePlacedTopCell_hull]
    exact hx)

end PlacedDual

section GlobalCertificate
variable (hd : 2 ≤ n+1) (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
  (I : CanonicalHostInput D k h s s₀ Cm Cz Cw Cr κ)
  (G : letI : Fintype (simplicialTopCells I.mesh.complex) :=
    (simplicialTopCells_finite _ I.mesh.finite_faces).fintype
    ConvexCellCover D (simplicialTopCellHull I.mesh.complex))
  (c : E (n+1)) {r : ℝ} (hr : 0 < r)
  (M : BoundaryFittedMesh Ω) (hDΩ : affinePlacedOpen c hr D ≤ Ω)
  (hIM : (affinePlacedMesh I.mesh c hr).complex ≤ M.complex)
  (K : Set (E (n+1)))
  (hsupport : physicalSectionScale c r '' tsupport (I.w : E (n+1) → ℝ) ⊆ K)
  (hpositive : ∀ x, 0 ≤ I.w x)

/-- Actual full-global-space positive certificate after arbitrary positive
similarity placement and actual mesh retention. No contraction bound on
r and no special subset of global probes are used. -/
def affineCanonical_placedGlobalCertificate :
    PositiveStageCertificate (affineTrialStage Ω hΩ k M) K s₀ Cr where
  input := affineExtendTest hDΩ
    (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' D I.w)
  support := (similarityTransport_tsupport_subset
    (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' I.w.hasCompactSupport).trans hsupport
  nonnegative := similarityTestFunction_nonnegative
    (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' D I.w hpositive
  unit := (affineExtendTest_eLpNorm hDΩ _ ∞).trans
    (affineSimilarityTest_unit (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' I.w I.unit)
  dual := affineSubmeshZeroExtension (affinePlacedMesh I.mesh c hr) M hDΩ hIM
    (affineCanonicalPlacedDual I G c hr)
  signal_bound := by
    rw [affineExtendTest_H01]
    change s₀ ≤ |H01_dirichlet (affinePlacedOpen c hr D)
      (H01_test _ (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1)))
        c hr.ne' D I.w)) (affineCanonicalPlacedDual I G c hr : H01 _)|
    rw [affineCanonicalPlacedDual_signal I G c hr hd]
    exact I.signalLower.trans (le_abs_self s)
  allProbe := by
    intro u
    apply affineSubmesh_freeReaction_bound (affinePlacedMesh I.mesh c hr) M hDΩ hIM
      (affineCanonicalPlacedDual I G c hr : H01 _) Cr ?_ u
    exact affineCanonicalPlacedDual_freeReaction I G c hr hd

theorem affineCanonical_placedGlobalCertificate_signal :
    H01_dirichlet Ω
      (H01_test Ω (affineCanonical_placedGlobalCertificate hd hΩ I G c hr M hDΩ hIM
        K hsupport hpositive).input)
      (affineCanonical_placedGlobalCertificate hd hΩ I G c hr M hDΩ hIM
        K hsupport hpositive).dual.val = s := by
  change H01_dirichlet Ω (H01_test Ω (affineExtendTest hDΩ
    (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' D I.w)))
    (H01_inclusion hDΩ (affineCanonicalPlacedDual I G c hr : H01 _)) = s
  rw [affineExtendTest_H01]
  exact affineCanonicalPlacedDual_signal I G c hr hd

/-- The actual global source pays precisely the physical r^(d-2)
similarity factor, followed by the existing canonical weak-gradient bound
on one fixed compact source set. -/
theorem affineCanonical_placedGlobalCertificate_energy
    (K₀ : Set (E (n+1))) (hK₀ : IsCompact K₀)
    (hsupport₀ : tsupport (I.w : E (n+1) → ℝ) ⊆ K₀) :
    ‖H01_gradient Ω (H01_test Ω
      (affineCanonical_placedGlobalCertificate hd hΩ I G c hr M hDΩ hIM
        K hsupport hpositive).input)‖^2 ≤
      r^((n+1)-2) * ((Cw/h) * ‖compactIndicatorL2 K₀ hK₀‖)^2 := by
  change ‖H01_gradient Ω (H01_test Ω (affineExtendTest hDΩ
    (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' D I.w)))‖^2 ≤ _
  rw [affineExtendTest_gradient]
  exact affineCanonical_similarity_source_energy hd
    (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr I K₀ hK₀ hsupport₀

end GlobalCertificate
end RitzPk.Completion
