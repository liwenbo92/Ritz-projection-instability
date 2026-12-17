import RitzPk.Completion.Core.AffineInsertionSubmesh
import RitzPk.Geometry.HostCompletion

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Distributions ENNReal

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

/-- Domain enlargement preserves the literal smooth function and its
support. It does not restrict a general ambient function to H01(D). -/
def affineExtendTest (hDΩ : D ≤ Ω) (φ : TestFunction D ℝ ⊤) :
    TestFunction Ω ℝ ⊤ :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hDΩ⟩

@[simp] theorem affineExtendTest_apply (hDΩ : D ≤ Ω)
    (φ : TestFunction D ℝ ⊤) (x : E d) : affineExtendTest hDΩ φ x = φ x := rfl

/-- The enlarged test is exactly the existing H01 inclusion. Equality of
its real L2 value classes identifies the full weak-gradient graph. -/
theorem affineExtendTest_H01 (hDΩ : D ≤ Ω) (φ : TestFunction D ℝ ⊤) :
    H01_test Ω (affineExtendTest hDΩ φ) = H01_inclusion hDΩ (H01_test D φ) := by
  apply H01_value_injective Ω
  apply Lp.ext
  exact (testPairLinear_value_ae Ω (affineExtendTest hDΩ φ)).trans
    (testPairLinear_value_ae D φ).symm

/-- The literal source has the same restricted essential norm in the
larger actual domain, because it already vanishes outside the smaller one. -/
theorem affineExtendTest_eLpNorm (hDΩ : D ≤ Ω)
    (φ : TestFunction D ℝ ⊤) (p : ℝ≥0∞) :
    eLpNorm (affineExtendTest hDΩ φ : E d → ℝ) p
        (volume.restrict (Ω : Set (E d))) =
      eLpNorm (φ : E d → ℝ) p (volume.restrict (D : Set (E d))) := by
  calc
    _ = eLpNorm (H01_value Ω (H01_test Ω (affineExtendTest hDΩ φ))) p
        (volume.restrict (Ω : Set (E d))) :=
      (eLpNorm_congr_ae (ae_restrict_of_ae
        (testPairLinear_value_ae Ω (affineExtendTest hDΩ φ)))).symm
    _ = eLpNorm (H01_value D (H01_test D φ)) p
        (volume.restrict (D : Set (E d))) := by
      rw [affineExtendTest_H01]
      exact inclusion_eLpNorm D Ω hDΩ (H01_test D φ) p
    _ = _ := eLpNorm_congr_ae (ae_restrict_of_ae (testPairLinear_value_ae D φ))

@[simp] theorem affineExtendTest_gradient (hDΩ : D ≤ Ω)
    (φ : TestFunction D ℝ ⊤) :
    H01_gradient Ω (H01_test Ω (affineExtendTest hDΩ φ)) =
      H01_gradient D (H01_test D φ) := by
  rw [affineExtendTest_H01, H01_inclusion_gradient]

section CanonicalCertificate
variable (hΩ : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ)
  {h s s₀ Cm Cz Cw Cr κ : ℝ}
  (I : CanonicalHostInput D k h s s₀ Cm Cz Cw Cr κ)
  (M : BoundaryFittedMesh Ω) (hDΩ : D ≤ Ω) (hIM : I.mesh.complex ≤ M.complex)
  (K : Set (E d)) (hsupport : tsupport (I.w : E d → ℝ) ⊆ K)
  (hpositive : ∀ x, 0 ≤ I.w x)

/-- Actual construction of the positive certificate in the complete
global Pk trial space. The free local reaction is consumed for every
global probe through the proved submesh restriction theorem. -/
def affineCanonical_globalCertificate :
    PositiveStageCertificate (affineTrialStage Ω hΩ k M) K s₀ Cr where
  input := affineExtendTest hDΩ I.w
  support := hsupport
  nonnegative := hpositive
  unit := (affineExtendTest_eLpNorm hDΩ I.w ∞).trans I.unit
  dual := affineSubmeshZeroExtension I.mesh M hDΩ hIM I.z
  signal_bound := by
    rw [affineExtendTest_H01]
    change s₀ ≤ |H01_dirichlet D (H01_test D I.w) (I.z : H01 D)|
    rw [I.actualSignal]
    exact I.signalLower.trans (le_abs_self s)
  allProbe := by
    intro u
    apply affineSubmesh_freeReaction_bound I.mesh M hDΩ hIM (I.z : H01 D) Cr ?_ u
    intro p B hB hp
    exact I.fullReaction p B hB hp

/-- The actual signal, rather than just its lower bound, is retained. -/
theorem affineCanonical_globalCertificate_signal :
    H01_dirichlet Ω
      (H01_test Ω (affineCanonical_globalCertificate hΩ k I M hDΩ hIM K hsupport hpositive).input)
      (affineCanonical_globalCertificate hΩ k I M hDΩ hIM K hsupport hpositive).dual.val = s := by
  change H01_dirichlet Ω (H01_test Ω (affineExtendTest hDΩ I.w))
    (H01_inclusion hDΩ (I.z : H01 D)) = s
  rw [affineExtendTest_H01]
  exact I.actualSignal

/-- Same-coordinate insertion does not change the actual source energy.
The physical similarity factor must be paid before using this theorem. -/
theorem affineCanonical_globalCertificate_sourceGradient :
    ‖H01_gradient Ω (H01_test Ω
      (affineCanonical_globalCertificate hΩ k I M hDΩ hIM K hsupport hpositive).input)‖ =
      ‖H01_gradient D (H01_test D I.w)‖ := by
  change ‖H01_gradient Ω (H01_test Ω (affineExtendTest hDΩ I.w))‖ = _
  rw [affineExtendTest_gradient]

end CanonicalCertificate
end RitzPk.Completion
